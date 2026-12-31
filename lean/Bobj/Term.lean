import Bobj.Signature

/-! # Terms: construction, equality, printing, substitution -/

namespace Bobj

/-- Reduce a term in a module; defined in `Bobj.Engine`. -/
@[extern "bobj_normal_form"]
opaque normalForm (m : ModId) (t : TermId) : M TermId

def newSubs (a : Array TermId) : M Nat := do
  if a.isEmpty then return 0
  pushRef (← read).subs (a)

def tVar (v : Var) : M TermId :=
  allocT { head := .var v, subs := 0, retract := #[none], sort := v.sort }

/-- A term over the array `sid` of subterms, which stays shared.  Without a
signature the sorts of the arguments have to match exactly. -/
def mkShared (sig : Option ModData) (o : Op) (sid : Nat) : M TermId := do
  let args := (← (← read).subs.get)[sid]!
  if o.arity != args.size then
    fail .term s!"{o.name} expects {o.arity} arguments."
  let mut ret : Array (Option Srt) := Array.mkEmpty args.size
  let mut hasR := false
  for i in [0:args.size] do
    let d ← getT args[i]!
    let want := o.args[i]!
    let bad : M (Option Srt) :=
      fail .term s!"The {i}-th arguments of {o.name} should be {want.name}."
    let r ← if d.sort == want then pure none else
      match sig with
      | none => bad
      | some s =>
        if s.isSub d.sort want then pure none
        else if s.isSub want d.sort then pure (some want)
        else match s.canApply want d.sort with
          | some t => pure (some t)
          | none =>
            if (s.directSupers want).size == 1 && (s.directSupers d.sort).size == 1 then
              pure (some want)
            else bad
    ret := ret.push r
    hasR := hasR || d.hasRetract
  let isR ← if o.name.startsWith "r:" then pure ((← getAttr o).info == "system-retract") else pure false
  let t ← allocT { head := .op o, subs := sid, retract := ret, sort := o.res, hasRetract := hasR || isR }
  for a in args do modT a fun d => { d with parent := some t }
  return t

def mk? (sig : Option ModData) (o : Op) (args : Array TermId) : M TermId := do
  mkShared sig o (← newSubs args)
def mkT (s : ModData) (o : Op) (args : Array TermId) : M TermId := mk? (some s) o args
/-- `new Term(op, args)` -/
def mk0 (o : Op) (args : Array TermId := #[]) : M TermId := mk? none o args

namespace TermData
def var? (d : TermData) : Option Var := match d.head with | .var v => some v | _ => none
def op? (d : TermData) : Option Op := match d.head with | .op o => some o | _ => none
def isVar (d : TermData) : Bool := d.head matches .var _
def isConst (d : TermData) : Bool := match d.head with | .op o => o.isConst | _ => false
def isComposite (d : TermData) : Bool := match d.head with | .op o => !o.isConst | _ => false
def headRetract (d : TermData) : Bool := d.retract.any (·.isSome)
end TermData

def topIs (t : TermId) (key : String) : M Bool := do
  return match (← getT t).head with | .op o => o.key == key | _ => false

partial def copyT (sig : Option ModData) (t : TermId) : M TermId := do
  let d ← getT t
  match d.head with
  | .var v => tVar v
  | .op o => mk? sig o (← (← subsOf d).mapM (copyT sig))

partial def needRetract (t : TermId) : M Bool := do
  let d ← getT t
  if d.headRetract then return true
  (← subsOf d).anyM needRetract

/-! ## Associative arguments and equality -/

partial def assocSubs0 (t : TermId) (o : Op) (acc : Array TermId) : M (Array TermId) := do
  let d ← getT t
  match d.head with
  | .op p =>
    if p == o then
      let k ← subsOf d
      assocSubs0 k[1]! o (← assocSubs0 k[0]! o acc)
    else return acc.push t
  | _ => return acc.push t

partial def assocSubsS (s : ModData) (t : TermId) (o : Op) (acc : Array TermId) : M (Array TermId) := do
  let d ← getT t
  match d.head with
  | .op p =>
    if p == o || (p.arity == 2 && (s.opLess p o || s.opLess o p)) then
      let k ← subsOf d
      assocSubsS s k[1]! o (← assocSubsS s k[0]! o acc)
    else return acc.push t
  | _ => return acc.push t

/-- `getAssocSubterms(op)`; `op` has to be associative. -/
def assocSubs (t : TermId) (o : Op) : M (Array TermId) := assocSubs0 t o #[]
def assocSubsG (s : ModData) (t : TermId) (o : Op) : M (Array TermId) := assocSubsS s t o #[]

/-- Match the elements of two arrays up to order, first fit. -/
def sameBag (eq : TermId → TermId → M Bool) (a b : Array TermId) : M Bool := do
  if a.size != b.size then return false
  let mut b := b
  for x in a do
    match ← b.findIdxM? (eq x) with
    | some j => b := b.eraseIdxIfInBounds j
    | none => return false
  return true

def sameList (eq : TermId → TermId → M Bool) (a b : Array TermId) : M Bool := do
  if a.size != b.size then return false
  for i in [0:a.size] do
    if !(← eq a[i]! b[i]!) then return false
  return true

/-- `Term.equals(Object)`: equality modulo associativity and commutativity. -/
partial def eqT (a b : TermId) : M Bool := do
  if a == b then return true
  let da ← getT a
  let db ← getT b
  match da.head, db.head with
  | .var v, .var w => return v == w
  | .op o, .op p =>
    if o != p then return false
    let at_ ← getAttr o
    if at_.assoc then
      let x ← assocSubs a o
      let y ← assocSubs b p
      if at_.comm then sameBag eqT x y else sameList eqT x y
    else sameList eqT (← subsOf da) (← subsOf db)
  | _, _ => return false

/-- A hidden term is compared modulo axioms only in behavioral contexts. -/
partial def allBehavioral (t : Option TermId) : M Bool := do
  match t with
  | none => return true
  | some t =>
    let d ← getT t
    match d.head with
    | .op o => if (← getAttr o).behavioral then allBehavioral d.parent else return false
    | _ => return true

def containsT (eq : TermId → TermId → M Bool) (l : Array TermId) (t : TermId) : M Bool :=
  l.anyM fun x => eq t x

/-- `subst(var, term)` over the signature `sig`, or over none. -/
partial def substVar (sig : Option ModData) (t : TermId) (v : Var) (r : TermId) : M TermId := do
  let d ← getT t
  match d.head with
  | .var w => if w == v then return r else tVar w
  | .op o => mk? sig o (← (← subsOf d).mapM fun k => substVar sig k v r)

/-- Replace the maximal non-Boolean parts of a proposition by variables. -/
partial def extract (l : IO.Ref (Array TermId)) (t : TermId) : M TermId := do
  let d ← getT t
  let k ← subsOf d
  match d.head with
  | .op o =>
    if o.key == keyTrue || o.key == keyFalse then return ← mk0 o
    if o.key == keyAnd || o.key == keyOr then
      let a ← extract l k[0]!
      let b ← extract l k[1]!
      return ← mk0 o #[a, b]
    if o.key == keyNot then return ← mk0 o #[← extract l k[0]!]
  | _ => pure ()
  let ts ← l.get
  let i ← match ← ts.findIdxM? (eqT t) with
    | some i => pure i
    | none => l.modify (·.push t); pure ts.size
  tVar (← newVar s!"B{i}" (.new "Bool" mTV))

/-- Truth tables: equality for all values of the variables `B0 … B(n-1)`. -/
partial def boolEq (a b : TermId) (n : Nat) : M Bool := do
  match n with
  | 0 =>
    let old := (← getSt).trace
    modSt fun s => { s with trace := false }
    let bool := (← getBI).bool
    let a ← normalForm bool a
    let b ← normalForm bool b
    modSt fun s => { s with trace := old }
    eqT a b
  | n + 1 =>
    let v ← newVar s!"B{n}" boolSort
    let at_ (o : M Op) : M Bool := do
      let c ← mk0 (← o)
      let x ← substVar none a v c
      let y ← substVar none b v c
      boolEq x y n
    if ← at_ trueOp then at_ falseOp else return false

/-- `equals(sig, term)`: also identifies overloaded operations, and
propositions with the same truth table. -/
partial def eqS (s : ModData) (a b : TermId) : M Bool := do
  if a == b then return true
  let da ← getT a
  let db ← getT b
  let r ← match da.head, db.head with
    | .var v, .var w => pure (v == w)
    | .op o, .op p =>
      if o == p || s.opLess o p || s.opLess p o then
        let x ← subsOf da
        let y ← subsOf db
        let at_ ← getAttr o
        let ok ← if (at_.assoc || at_.comm) && da.sort.isHidden then allBehavioral da.parent else pure true
        if at_.assoc && ok then
          if !(← getAttr p).assoc then pure true else
          let x ← assocSubsG s a o
          let y ← assocSubsG s b p
          if at_.comm then sameBag (eqS s) x y else sameList (eqS s) x y
        else if at_.comm && !at_.assoc then
          if (← eqS s x[0]! y[0]!) && (← eqS s x[1]! y[1]!) then pure true
          else if ok then pure ((← eqS s x[0]! y[1]!) && (← eqS s x[1]! y[0]!))
          else pure false
        else sameList (eqS s) x y
      else pure false
    | _, _ => pure false
  if r then return true
  if da.sort == boolSort && db.sort == boolSort && da.sort.sys && db.sort.sys then
    -- only worthwhile when some connective is at the top of either side
    let conn (d : TermData) := match d.head with
      | .op o => o.key == keyAnd || o.key == keyOr || o.key == keyNot
      | _ => false
    if !(conn da || conn db) && !(da.isConst && db.isConst) then
      -- both sides become variables: equal only if the terms are
      return ← eqT a b
    let l ← IO.mkRef #[]
    let r ← tryOpt do
      let x ← extract l a
      let n := (← l.get).size
      let y ← extract l b
      if n == (← l.get).size && (!(← eqT x a) || !(← eqT y b)) then boolEq x y n
      else return false
    return r.getD false
  return false

partial def isSubterm (a t : TermId) : M Bool := do
  if ← eqT a t then return true
  (← kids t).anyM (isSubterm a)

/-! ## Printing -/

private def joinHole (r sub next : String) : String :=
  let r := trimEnd r
  let r := if r.endsWith "[" || r.endsWith "(" then r else r ++ " "
  let r := r ++ sub
  if next.startsWith "]" || next.startsWith ")" then r ++ next else r ++ " " ++ next

/-- `toString()` and, with `full`, `toFullString()`, which shows retracts. -/
partial def strT (t : TermId) (full : Bool := false) : M String := do
  let d ← getT t
  match d.head with
  | .var v => return v.name
  | .op o =>
    if o.isConst then return o.name
    let ks ← subsOf d
    if !o.isMix then
      let mut r := o.name ++ "("
      for i in [0:ks.size] do
        if i > 0 then r := r ++ ", "
        r := r ++ (← arg ks[i]! d.retract[i]!)
      return r ++ ")"
    let at_ ← getAttr o
    if at_.assoc && o.startsHole && o.endsHole then
      let xs ← assocSubs t o
      let mid := o.pieces[1]!
      if mid.isEmpty && full then
        let ps ← xs.toList.mapM fun x => do
          let s ← strT x
          return if (← getT x).isComposite then "(" ++ s ++ ")" else s
        return " ".intercalate ps
      let ps ← xs.toList.mapM fun x => do
        let s ← strT x true
        return match (← getT x).head with
          | .op p => if !p.isConst && p.isMix then "(" ++ s ++ ")" else s
          | _ => s
      return (if mid.isEmpty then " " else " " ++ mid ++ " ").intercalate ps
    let mut r := o.pieces[0]!
    let clean := o.cleanName
    for i in [0:ks.size] do
      let k := ks[i]!
      let mut sub ← arg k d.retract[i]!
      if let .op p := (← getT k).head then
        if !p.isConst && p.isMix && p.cleanName != "==" then
          let par ← if p.cleanName == "and" || clean == "==" then pure full
            else if full then pure !(at_.prio > (← getAttr p).prio)
            else pure true
          if par then sub := "(" ++ sub ++ ")"
      r := joinHole r sub o.pieces[i+1]!
    return r.trim
where
  arg (k : TermId) (ret : Option Srt) : M String := do
    let s ← strT k full
    match ret with
    | some x =>
      if full && (← getSt).showRetract then
        return s!"r:{(← getT k).sort.name}>{x.name}({s})"
      else return s
    | none => return s

partial def structT (s : ModData) (t : TermId) (mods : Bool) (st : String := "") : M String := do
  let d ← getT t
  match d.head with
  | .var v => return st ++ s.varStr v ++ "\n"
  | .op o =>
    let mut r := st ++ (← s.opStr o).drop 3 ++ (if mods then s!" in {o.mod}" else "") ++ "\n"
    for k in ← subsOf d do r := r ++ (← structT s k mods (st ++ "  "))
    return r

def eqnStr (e : Equation) : M String := do
  let n := match e.name with | some n => s!"[{n}] " | none => ""
  let l ← strT e.left
  let r ← strT e.right
  match e.cond with
  | some c => return s!"{n}cq {l} = {r} if {← strT c}"
  | none => return s!"{n}eq {l} = {r}"

/-! ## Variables, search, transformation -/

partial def varsOf (t : TermId) (acc : Array Var := #[]) : M (Array Var) := do
  let d ← getT t
  match d.head with
  | .var v => return if acc.contains v then acc else acc.push v
  | .op _ => (← subsOf d).foldlM (fun a k => varsOf k a) acc

def isGround (t : TermId) : M Bool := return (← varsOf t).isEmpty

partial def hasVar (t : TermId) (v : Var) : M Bool := do
  let d ← getT t
  match d.head with
  | .var w => return w == v
  | .op _ => (← subsOf d).anyM (hasVar · v)

partial def hasOpT (t : TermId) (key : String) : M Bool := do
  let d ← getT t
  match d.head with
  | .var _ => return false
  | .op o => if o.key == key then return true else (← subsOf d).anyM (hasOpT · key)

/-- Rebuild a term over `s` with changed operations and variables. -/
partial def mapT (s : ModData) (fo : Op → M Op) (fv : Srt → Srt) (t : TermId) : M TermId := do
  let d ← getT t
  match d.head with
  | .var v => tVar (← v.reSort (fv v.sort))
  | .op o =>
    let o ← fo o
    mkT s o (← (← subsOf d).mapM (mapT s fo fv))

partial def chOpT (s : ModData) (frm to : Op) (t : TermId) : M TermId := do
  let d ← getT t
  match d.head with
  | .var v => tVar v
  | .op o =>
    let p ← if o == frm then pure to else do
      let p ← o.copy
      modAttr p fun a =>
        let f (x : Option Op) := match x with
          | some i => if i == frm then some to else x
          | none => none
        { a with id := f a.id, implicitId := f a.implicitId }
      pure p
    mkT s p (← (← subsOf d).mapM (chOpT s frm to))

/-! ## Substitutions -/

abbrev Subst := Array (Var × TermId)

def Subst.get? (h : Subst) (v : Var) : Option TermId :=
  match h.find? fun (w, _) => w.uid == v.uid with
  | some (_, t) => some t
  | none => (h.find? fun (w, _) => w == v).map (·.2)

/-- `Hashtable.put`, keyed by the identity of the variable. -/
def Subst.put (h : Subst) (v : Var) (t : TermId) : Subst :=
  match h.findIdx? fun (w, _) => w.uid == v.uid with
  | some i => h.modify i fun (w, _) => (w, t)
  | none => h.push (v, t)

/-- The first overloaded operation that needs no retract, or else the last
attempt that failed quietly. -/
def minimumTerm (s : ModData) (o : Op) (sid : Nat) : M (Option TermId) := do
  let pool ← compatOps s o
  if pool.size ≤ 1 then
    match ← tryOpt (mkShared (some s) (pool[0]?.getD o) sid) with
    | some t => return if ← needRetract t then none else some t
    | none => return none
  for p in pool do
    if let some t ← tryOpt (mkShared (some s) p sid) then
      if !(← needRetract t) then return some t
  return none

/-- The sort that `~setsort~` gives to a term, if it is allowed. -/
def castSort (s : ModData) (cur want : Srt) : Option Srt :=
  if s.isSub cur want then some cur
  else if s.isSub want cur || (s.canApply want cur).isSome || s.commonSuper want cur then some want
  else none

partial def substT (s : ModData) (h : Subst) (t : TermId) : M TermId := do
  let d ← getT t
  match d.head with
  | .var v =>
    match h.get? v with
    | some r =>
      let rd ← getT r
      match rd.head with
      | .var w => tVar w
      | .op o => mkShared (some s) o rd.subs
    | none => tVar v
  | .op o =>
    let ks ← (← subsOf d).mapM (substT s h)
    if s.explicitRetract && o.name.startsWith "r:" && (← getAttr o).info == "system-retract" then
      if s.isSub (← getT ks[0]!).sort o.res then return ks[0]!
      return ← mkT s o ks
    if o.key == keySetsort && (← o.isSys) then
      let r := ks[1]!
      let n := match (← getT ks[0]!).head with | .op p => p.name | .var v => v.name
      let some want := (s.sortNamed n)[0]? | fail .term s!"unknown sort {n}"
      match castSort s (← getT r).sort want with
      | some x => modT r fun d => { d with sort := x }; return r
      | none => fail .term s!"Sort casting error when cast {(← getT r).sort.name} to {n}"
    let sid ← newSubs ks
    match ← minimumTerm s o sid with
    | some r => return r
    | none => mkShared (some s) o sid

/-- `getMatch(pattern, sig)`: matching without axioms. -/
partial def plainMatch (s : ModData) (t p : TermId) : M (Option Subst) := do
  let dp ← getT p
  let d ← getT t
  match dp.head, d.head with
  | .var v, h =>
    if !(d.sort == dp.sort || s.isSub d.sort dp.sort || s.commonSuper d.sort dp.sort) then return none
    match h with
    | .op o => match ← tryOpt (mkShared (some s) o d.subs) with
      | some r => return some #[(v, r)]
      | none => return some #[]
    | .var w => return some #[(v, ← tVar w)]
  | _, .var _ => return none
  | .op q, .op o =>
    if q != o then return none
    let ks ← subsOf d
    let ps ← subsOf dp
    let mut r : Subst := #[]
    for i in [0:ks.size] do
      let some m ← plainMatch s ks[i]! ps[i]! | return none
      for (v, x) in m do
        match r.find? (·.1 == v) with
        | none => r := r.push (v, x)
        | some (_, y) => if !(← eqT x y) then return none
    return some r

/-! ## Equations -/

def eqnEq (a b : Equation) : M Bool := do
  if a.uid == b.uid && a.uid != 0 then return true
  if !(← eqT a.left b.left) || !(← eqT a.right b.right) then return false
  match a.cond, b.cond with
  | some x, some y => eqT x y
  | none, none => return true
  | _, _ => return false

def hasEqn (l : Array Equation) (e : Equation) : M Bool := l.anyM (eqnEq · e)

def newEqn (left right : TermId) (cond : Option TermId := none) (info : String := "") : M Equation :=
  return { uid := (← newUid) + 1, left, right, cond, info }

/-- A new equation with name and information of `e`; the condition is changed last. -/
def Equation.mapM (e : Equation) (f : TermId → M TermId) : M Equation := do
  let l ← f e.left
  let r ← f e.right
  let c ← e.cond.mapM f
  return { ← newEqn l r c e.info with name := e.name, home := e.home, line := e.line }

end Bobj
