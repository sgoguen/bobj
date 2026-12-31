import Bobj.Term
import Bobj.Float

/-! # The rewriting engine

A port of the Java class `RewriteEngine`: matching modulo associativity,
commutativity and their combination, evaluation strategies, conditional
equations, built-in arithmetic, and rewriting inside of larger AC or A terms
("special" redexes).  The order in which equations, positions and matches are
tried is the one of the original. -/

namespace Bobj

structure Engine where
  s : ModData
  /-- equations by the name of the operation on top of the left side,
  followed by `retracts` and `varRules` -/
  rules : Std.HashMap String (Array Equation)
  retracts : Array Equation
  varRules : Array Equation

def Engine.new (m : ModId) : M Engine := do
  let s ← getMod m
  let mut rules : Std.HashMap String (Array Equation) := {}
  let mut rets := #[]
  let mut vars := #[]
  for e in s.eqs do
    if !s.mask.isEmpty then
      if ← hasEqn s.mask e then continue
    match (← getT e.left).head with
    | .op o =>
      rules := rules.alter o.name fun l => some ((l.getD #[]).push e)
      if o.name.startsWith "r:" && (← getAttr o).info == "system-retract" then rets := rets.push e
    | .var _ => vars := vars.push e
  let extra := rets ++ vars
  if !extra.isEmpty then rules := rules.map fun _ l => l ++ extra
  return { s, rules, retracts := rets, varRules := vars }

def Engine.rulesFor (g : Engine) (n : String) : Array Equation :=
  match g.rules[n]? with
  | some l => l
  | none => g.retracts ++ g.varRules

def cleanCache : M Unit := do
  let c ← read
  c.cache.set {}
  c.cacheSize.set 0
  c.steps.set #[]

/-- 1 for true, 0 for false, -1 for anything else. -/
partial def boolValue (t : TermId) : M Int := do
  let d ← getT t
  let .op o := d.head | return -1
  if o.key == keyTrue then return 1
  if o.key == keyFalse then return 0
  let ks ← subsOf d
  if o.key == keyAnd then
    let a ← boolValue ks[0]!
    if a == 0 then return 0
    if a == 1 then return ← boolValue ks[1]!
  else if o.key == keyOr then
    let a ← boolValue ks[0]!
    if a == 1 then return 1
    if a == 0 then return ← boolValue ks[1]!
  else if o.key == keyNot then
    let a ← boolValue ks[0]!
    if a == 1 then return 0
    if a == 0 then return 1
  return -1

structure Redex where
  point : TermId
  term : TermId
  pos : Nat

/-- A match of a part of an associative term, with what is left over. -/
structure PartMatch where
  subst : Subst
  /-- AC: the arguments not matched -/
  rest : Array TermId := #[]
  /-- A: what stands before and after the matched arguments -/
  before : Option TermId := none
  after : Option TermId := none

namespace Subst
/-- Lookup by identity of the variable only. -/
def byId? (h : Subst) (v : Var) : Option TermId :=
  (h.find? fun (w, _) => w.uid == v.uid).map (·.2)
/-- Lookup by name and sort. -/
def byEq? (h : Subst) (v : Var) : Option TermId := (h.find? fun (w, _) => w == v).map (·.2)
end Subst

/-- Add the pairs of `b` to `a`; fails on different values. -/
def mergeSubst (a b : Subst) (look : Subst → Var → Option TermId := Subst.byEq?)
    (eq : TermId → TermId → M Bool := eqT) : M (Option Subst) := do
  let mut r := a
  for (v, t) in b do
    match look r v with
    | none => r := r.put v t
    | some u => if !(← eq t u) then return none
  return some r

/-- `combineSubst`: only the original pairs of `a` are compared. -/
def combineSubst (a b : Subst) : M (Option Subst) := do
  let mut r := a
  for (v, t) in b do
    match a.byEq? v with
    | none => r := r.put v t
    | some u => if !(← eqT u t) then return none
  return some r

partial def combineAll (l : List (Array Subst)) : M (Array Subst) := do
  match l with
  | [] => return #[]
  | [x] => return x
  | x :: xs =>
    let ys ← combineAll xs
    let mut r := #[]
    for a in x do for b in ys do
      if let some c ← combineSubst a b then r := r.push c
    return r

/-! ## Splitting the arguments of associative operations

`none` stands for a piece that cannot be built. -/

abbrev Pieces := Array (Option TermId)

def joinPiece (s : ModData) (o : Op) (a b : Option TermId) : M (Option TermId) := do
  match a, b with
  | some a, some b => minimumTerm s o (← newSubs #[a, b])
  | _, _ => return none

def joinPieces (s : ModData) (o : Op) (l : List TermId) : M (Option TermId) := do
  match l with
  | [] => return none
  | x :: xs => xs.foldlM (fun a b => joinPiece s o a (some b)) (some x)

partial def splitsA (s : ModData) (o : Op) (data pats : List TermId) : M (Array Pieces) := do
  match pats with
  | [] => return #[]
  | [_] => if data.isEmpty then return #[] else return #[#[← joinPieces s o data]]
  | p :: ps =>
    if pats.length == data.length then return #[(data.map some).toArray]
    if pats.length > data.length then return #[]
    if !(← getT p).isVar then
      let r ← splitsA s o data.tail ps
      return r.map fun l => #[data.head?] ++ l
    let mut out := #[]
    let mut acc : Option TermId := none
    for i in [0:data.length - ps.length + 1] do
      acc ← if i == 0 then pure data[0]? else joinPiece s o acc data[i]?
      let r ← splitsA s o (data.drop (i+1)) ps
      out := out ++ r.map fun l => #[acc] ++ l
    return out

/-- All ordered choices of `n` elements, with the rest. -/
partial def choices (data : List TermId) (n : Nat) : List (List TermId × List TermId) :=
  if n == 0 || n ≥ data.length then [] else
  (List.range data.length).flatMap fun i =>
    let x := data[i]!
    let d := data.eraseIdx i
    if n == 1 then [([x], d)]
    else (choices d (n-1)).map fun (p, r) => (x :: p, r)

partial def splitsAC (s : ModData) (o : Op) (data pats : List TermId) : M (Array Pieces) := do
  match pats with
  | [] => return #[]
  | [_] => if data.isEmpty then return #[] else return #[#[← joinPieces s o data]]
  | p :: ps =>
    if pats.length > data.length then return #[]
    let mut out := #[]
    if !(← getT p).isVar then
      for i in [0:data.length] do
        let r ← splitsAC s o (data.eraseIdx i) ps
        out := out ++ r.map fun l => #[data[i]?] ++ l
    else
      for i in [0:data.length - ps.length + 1] do
        for (c, d) in choices data i do
          let t ← joinPieces s o c
          let r ← splitsAC s o d ps
          out := out ++ r.map fun l => #[t] ++ l
    return out

def need (t : Option TermId) : M TermId :=
  match t with | some t => return t | none => fail .term "null"

/-- `getAMatchPossibleHelp` -/
partial def windowSplits (s : ModData) (o : Op) (data pats : List TermId) : M (Array (List TermId)) := do
  match data, pats with
  | [], [] => return #[[]]
  | d :: ds, p :: ps =>
    if !(← getT p).isVar then
      return (← windowSplits s o ds ps).map (d :: ·)
    let mut out := #[]
    for j in [1:data.length + 1 - pats.length] do
      if let some r ← tryOpt do
          let mut t := d
          for x in ds.take j do t ← mkT s o #[t, x]
          let r ← windowSplits s o (data.drop (j+1)) ps
          return r.map (t :: ·)
      then out := out ++ r
    return out
  | _, _ => return #[]

/-! ## Built-in arithmetic -/

section Arith
def intConst (s : ModData) (v : Int) : M TermId := do
  let v := wrap32 v
  let so : Srt := if v > 0 then Srt.new "NzNat" (.atom "NZNAT") .plain sysDefault
    else if v == 0 then Srt.new "Zero" (.atom "NAT") .plain sysDefault
    else Srt.new "Int" (.atom "INT") .plain sysDefault
  mkT s (← newOp (toString v) #[] so (some so.mod)) #[]

def foldOp (s : ModData) (o : Op) (l : List TermId) (first : Option TermId) : M TermId := do
  let mut r := first
  for t in l do
    r ← match r with
      | none => pure (some t)
      | some a => some <$> mkT s o #[a, t]
  need r

/-- The value `v` combined with the terms that are not numbers. -/
def withInt (s : ModData) (o : Op) (l : List TermId) (v : Int) : M TermId := do
  if wrap32 v == 0 && !l.isEmpty then foldOp s o l none
  else foldOp s o l (some (← intConst s v))

def floatConst (s : ModData) (f : Float) : M TermId := do
  let so : Srt := .new "Float" (.atom "FLOAT") .plain sysDefault
  mkT s (← newOp (javaDouble f) #[] so (some so.mod)) #[]

def boolConst (s : ModData) (b : Bool) : M TermId := do
  mkT s (← if b then trueOp else falseOp) #[]

def constName? (t : TermId) : M (Option String) := do
  match (← getT t).head with
  | .op o => return if o.isConst then some o.name else none
  | .var _ => return none

def constInt? (t : TermId) : M (Option Int) := return (← constName? t).bind parseInt?
end Arith

private def tdiv (a b : Int) : Int := Int.tdiv a b
private def tmod (a b : Int) : Int := Int.tmod a b

partial def simplify (s : ModData) (t : TermId) : M TermId := do
  let d ← getT t
  if !d.hasRetract && !(s.sysSortNamed "Nat" "NAT") && !(s.sysSortNamed "Int" "INT")
      && !(s.sysSortNamed "Float" "FLOAT") && !(s.ops.any fun o => o.name == "_ < _" && o.mod.isAtomOf "QIDL") then
    return t
  go s t
where
  go (s : ModData) (t : TermId) : M TermId := do
    let d ← getT t
    let .op o := d.head | return t
    let ts ← (← subsOf d).mapM (go s)
    let bi ← getBI
    let r ← match bi.intOps[o.key]? with
      | some i => tryOpt (int s t o ts i)
      | none =>
        if let some i := bi.floatOps[o.key]? then return ← float s t o ts i
        tryOpt (other s t d o ts)
    match r with
    | some (some r) => return r
    | _ => match ← tryOpt (mkT s o ts) with
      | some r => return r
      | none => return t
  /-- Split the arguments into numbers and other terms. -/
  numbers (s : ModData) (t : TermId) (o : Op) (ok : Int → Bool) : M (List Int × List TermId) := do
    let mut ns := []
    let mut rest := []
    for x in ← assocSubsG s t o do
      let x ← go s x
      match ← constInt? x with
      | some v => if ok v then ns := v :: ns else rest := x :: rest
      | none => rest := x :: rest
    return (ns.reverse, rest.reverse)
  num (t : TermId) : M Int := do
    match ← constInt? t with | some v => return v | none => fail .term "not a number"
  int (s : ModData) (t : TermId) (o : Op) (ts : Array TermId) (i : Nat) : M (Option TermId) := do
    let isC (k : Nat) : M Bool := return (← getT ts[k]!).isConst
    let un (f : Int → Option Int) : M (Option TermId) := do
      if ← isC 0 then
        match f (← num ts[0]!) with
        | some v => some <$> intConst s v
        | none => return none
      else return none
    let cmp (f : Int → Int → Bool) : M (Option TermId) := do
      if (← isC 0) && (← isC 1) then some <$> boolConst s (f (← num ts[0]!) (← num ts[1]!))
      else return none
    let bin (f : Int → Int → Option Int) : M (Option TermId) := do
      if (← isC 0) && (← isC 1) then
        match f (← num ts[0]!) (← num ts[1]!) with
        | some v => some <$> intConst s v
        | none => return none
      else return none
    let sum (ok : Int → Bool) : M (Option TermId) := do
      let (ns, rest) ← numbers s t o ok
      some <$> withInt s o rest (ns.foldl (fun a b => wrap32 (a + b)) 0)
    let prod (ok : Int → Bool) : M (Option TermId) := do
      let (ns, rest) ← numbers s t o ok
      let v := ns.foldl (fun a b => wrap32 (a * b)) 1
      if v == 1 && !rest.isEmpty then some <$> foldOp s o rest none
      else if v == 0 then some <$> intConst s 0
      else some <$> withInt s o rest v
    match i with
    | 10 => sum (· > 0)
    | 11 => un fun v => if v > 0 then some (v + 1) else none
    | 13 => un fun v => if v ≥ 0 then some (v + 1) else none
    | 14 => un fun v => if v > 0 then some (v - 1) else none
    | 15 => cmp (· > ·)
    | 16 => cmp (· < ·)
    | 17 => cmp (· ≤ ·)
    | 18 => cmp (· ≥ ·)
    | 19 => sum fun _ => true
    | 20 => prod (· ≥ 0)
    | 21 => cmpNZ (fun a b => tmod b a == 0) s ts
    | 22 => cmp (· == ·)
    | 23 => un fun v => some (-v)
    | 24 => un fun v => some (v + 1)
    | 25 => un fun v => some (v - 1)
    | 26 => un fun v => if v != 0 then some (-v) else none
    | 27 => sum fun _ => true
    | 28 => bin fun a b => some (a - b)
    | 29 => prod fun _ => true
    | 30 => cmp (· < ·)
    | 31 => cmp (· ≤ ·)
    | 32 => cmp (· > ·)
    | 33 => cmp (· ≥ ·)
    | 34 => bin fun a b => if b != 0 then some (tdiv a b) else none
    | 35 => bin fun a b => if b != 0 then some (tmod a b) else none
    | 36 => cmpNZ (fun a b => tmod b a == 0) s ts
    | _ => return none
  cmpNZ (f : Int → Int → Bool) (s : ModData) (ts : Array TermId) : M (Option TermId) := do
    if (← getT ts[0]!).isConst && (← getT ts[1]!).isConst then
      let a ← num ts[0]!
      let b ← num ts[1]!
      if a == 0 then return none
      some <$> boolConst s (f a b)
    else return none
  float (s : ModData) (t : TermId) (o : Op) (ts : Array TermId) (i : Nat) : M TermId := do
    let val (x : TermId) : M (Option Float) := do
      match (← constName? x).filter fun n => n.any Char.isDigit || n == "NaN" || n.endsWith "Infinity" with
      | some n => return some (parseFloat n)
      | none => return none
    let args : M (Array (TermId × Option Float)) := do
      (← assocSubsG s t o).mapM fun x => do
        let x ← go s x
        return (x, ← val x)
    let rest (l : Array (TermId × Option Float)) := (l.filterMap fun (x, v) => if v.isNone then some x else none).toList
    let vals (l : Array (TermId × Option Float)) := l.filterMap (·.2)
    let fin (l : List TermId) (unit v : Float) : M TermId := do
      if v == unit then
        if l.isEmpty then floatConst s 0.0 else foldOp s o l none
      else foldOp s o l (some (← floatConst s v))
    let un (f : Float → Float) : M TermId := do
      match ← val ts[0]! with | some v => floatConst s (f v) | none => return t
    let cmp (f : Float → Float → Bool) : M TermId := do
      match ← val ts[0]!, ← val ts[1]! with
      | some a, some b => boolConst s (f a b)
      | _, _ => return t
    let r ← tryOpt <| match i with
      | 10 => do let l ← args; fin (rest l) 0.0 ((vals l).foldl (· + ·) 0.0)
      | 11 => do
        let l ← args
        let v := match l.toList with
          | [] => 0.0
          | (_, a) :: r => r.foldl (fun x (_, y) => x - y.getD 0.0) (a.getD 0.0)
        fin (rest l) 0.0 v
      | 12 => do
        let l ← args
        let v := (vals l).foldl (· * ·) 1.0
        if v == 0 then floatConst s 0.0 else fin (rest l) 1.0 v
      | 13 => do
        match ← val ts[0]!, ← val ts[1]! with
        | some a, some b => if b != 0 then floatConst s (a / b) else return t
        | _, some b => if b == 1 then return ts[0]! else return t
        | _, _ => return t
      | 14 => cmp (· < ·) | 15 => cmp (· ≤ ·) | 16 => cmp (· > ·) | 17 => cmp (· ≥ ·)
      | 18 => un Float.exp | 19 => un Float.log | 20 => un Float.sqrt | 21 => un Float.abs
      | 22 => un Float.sin | 23 => un Float.cos | 24 => un Float.atan
      | 25 => floatConst s 3.141592653589793
      | 26 => un fun v => -v
      | _ => return t
    return r.getD t
  other (s : ModData) (t : TermId) (d : TermData) (o : Op) (ts : Array TermId) : M (Option TermId) := do
    if o.name == "_ < _" && o.mod.isAtomOf "QIDL" && (← o.isSys) then
      if let (some a, some b) := (← constName? ts[0]!, ← constName? ts[1]!) then
        return ← some <$> boolConst s (a < b)
    else if o.name.startsWith "r:" && (← getAttr o).info == "system-retract" then
      let k := (← subsOf d)[0]!
      let ks := (← getT k).sort
      if s.isSub ks o.res then return some k
      if s.isSub ks o.args[0]! then
        if let some p := d.parent then
          let pd ← getT p
          if let (some i, .op po) := ((← subsOf pd).findIdx? (· == t), pd.head) then
            if po.args[i]! == o.res then return some k
    let r ← mkT s o ts
    let rs := (← getT r).sort
    if s.isSub d.sort rs || !(s.isSub rs d.sort) then modT r fun x => { x with sort := d.sort }
    return some r

/-! ## Matching and reduction -/

/-! ### Recording rewrites for the browser version -/

private def short (s : String) : String := if s.length > 1500 then s.take 1500 ++ " ..." else s

/-- Begin a rewrite of `t`; the result names it. -/
def recOpen (kind : String) (t : TermId) : M (Option Nat) := do
  let r ← (← read).recd.get
  if !r.on then return none
  let i := r.nodes.size
  if r.full then return some r.limit
  if i ≥ r.limit then
    modRec fun r => { r with full := true }
    return some r.limit
  let term ← strT t
  modRec fun r => { r with nodes := r.nodes.push { depth := r.depth, kind, term := short term }, depth := r.depth + 1 }
  return some i

private def recSet (i : Option Nat) (f : RecNode → RecNode) : M Unit := do
  if let some i := i then modRec fun r => { r with nodes := r.nodes.modify i f }

/-- It is finished, with this result. -/
def recClose (i : Option Nat) (t : TermId) : M Unit := do
  let some k := i | return
  let r ← (← read).recd.get
  let some n := r.nodes[k]? | return
  let s ← strT t
  modRec fun r => { r with nodes := r.nodes.modify k ({ · with result := short s }), depth := n.depth, closed := i }

/-- It did not take place after all. -/
def recDrop (i : Option Nat) : M Unit := do
  let some k := i | return
  modRec fun r => match r.nodes[k]? with
    | some n => { r with nodes := r.nodes.extract 0 k, depth := n.depth, full := false }
    | none => r

def recRule (i : Option Nat) (e : Equation) (h : Subst) : M Unit := do
  if i.isNone then return
  let text ← eqnStr e
  let binds ← h.mapM fun (v, t) => return (v.name, short (← strT t))
  recSet i fun n => { n with eqn := some e, eqnText := text, binds }

def recRight (i : Option Nat) (t : TermId) : M Unit := do
  if i.isNone then return
  let s ← strT t
  recSet i fun n => { n with right := short s }

/-- Note what the whole expression has become. -/
def recWhole (t : TermId) : M Unit := do
  let r ← (← read).recd.get
  if !r.on then return
  let some k := r.closed | return
  if (r.nodes[k]?.map (·.depth)) != some r.depth then return
  let s ← strT t
  modRec fun r => { r with nodes := r.nodes.modify k ({ · with whole := short s }), closed := none }

/-- A step without inner steps, if it changes anything. -/
def recBuiltin (kind : String) (t r : TermId) : M Unit := do
  if !(← recording) then return
  if (← strT t) != (← strT r) then
    let i ← recOpen kind t
    recClose i r
    recWhole r

def countRewrite : M Unit := do
  modSt fun s => { s with rewrites := s.rewrites + 1 }
  let s ← getSt
  if s.fuel > 0 && s.rewrites > s.fuel then
    fail .overflow s!"stopped after {s.fuel} rewrites, there might be an infinite reduction."

mutual

/-- Match the term `t` with the pattern `p`; the first match in the order of
the original implementation. -/
partial def Engine.getMatch (g : Engine) (t p : TermId) : M (Option Subst) := do
  let s := g.s
  let d ← getT t
  let dp ← getT p
  match dp.head with
  | .var v =>
    if !(d.sort == dp.sort || s.isSub d.sort dp.sort) then return none
    g.bindVar v dp.sort t d
  | .op q =>
    let .op o := d.head | return none
    let isRet ← if q.name.startsWith "r:" then pure ((← getAttr q).info == "system-retract") else pure false
    if o == q || s.opLess o q then
      let a ← getAttr o
      let ok ← if o.res.isHidden && (a.assoc || a.comm) then allBehavioral dp.parent else pure true
      if ok && a.assoc && !a.comm then
        let r ← tryOpt do
          let data ← assocSubsG s t o
          let pats ← assocSubsG s p q
          for c in ← splitsA s o data.toList pats.toList do
            if let some r ← g.matchPieces pats c then return some r
          return none
        return r.join
      if ok && a.assoc && a.comm then
        let ks ← subsOf d
        let ps ← subsOf dp
        let r ← do
          match ← g.getMatch ks[0]! ps[0]! with
          | none => pure none
          | some x => match ← g.getMatch ks[1]! ps[1]! with
            | none => pure none
            | some y => mergeSubst x y
        if r.isSome then return r
        let r ← tryOpt do
          g.matchAC o (← assocSubsG s t o) (← assocSubsG s p q)
        return r.join
      if ok && a.comm then
        let ks ← subsOf d
        let ps ← subsOf dp
        return ← g.matchBoth ks[0]! ks[1]! ps[0]! ps[1]!
      let ks ← subsOf d
      let ps ← subsOf dp
      let mut r : Subst := #[]
      for i in [0:ks.size] do
        let mut m ← g.getMatch ks[i]! ps[i]!
        if m.isNone then
          if let some st := a.strategy then
            if st.contains (-(i : Int)) then
              m ← g.getMatch (← g.reduce ks[i]!) ps[i]!
        match m with
        | none => return (← g.allMatches t p)[0]?
        | some h => match ← mergeSubst r h with
          | some r' => r := r'
          | none => return (← g.allMatches t p)[0]?
      return some r
    else if isRet then
      if s.isSub d.sort q.res then
        if d.sort == q.res then return none
        return ← g.getMatch t (← subsOf dp)[0]!
      else if s.isSub d.sort q.args[0]! then
        if let some pr := d.parent then
          let pd ← getT pr
          if let some i := (← subsOf pd).findIdx? (· == t) then
            if let some r := pd.retract[i]! then
              if s.isSub q.res r then return ← g.getMatch t (← subsOf dp)[0]!
      return none
    else return none

/-- Bind a variable to a copy of the term. -/
partial def Engine.bindVar (g : Engine) (v : Var) (vs : Srt) (t : TermId) (d : TermData) : M (Option Subst) := do
  let _ := t
  match d.head with
  | .op o =>
    if o.name.startsWith "r:" && (← getAttr o).info == "system-retract"
        && !(g.s.isSub o.args[0]! vs) then return none
    match ← tryOpt (mkShared (some g.s) o d.subs) with
    | some r => return some #[(v, r)]
    | none => return some #[]
  | .var w => return some #[(v, ← tVar w)]

partial def Engine.matchPieces (g : Engine) (pats : Array TermId) (c : Pieces) : M (Option Subst) := do
  let s := g.s
  let mut r : Subst := #[]
  for j in [0:pats.size] do
    let t ← need c[j]!
    let pd ← getT pats[j]!
    match pd.head with
    | .var v =>
      if !s.isSub (← getT t).sort pd.sort then return none
      match r.byId? v with
      | none => r := r.put v t
      | some u => if !(← eqS s u t) then return none
    | _ =>
      let some m ← g.getMatch t pats[j]! | return none
      match ← mergeSubst r m Subst.byId? (eqS s) with
      | some x => r := x
      | none => return none
  return some r

/-- Two arguments and two patterns, in both orders. -/
partial def Engine.matchBoth (g : Engine) (a b p q : TermId) : M (Option Subst) := do
  let two (x y p q : TermId) : M (Option Subst) := do
    let some m ← g.getMatch x p | return none
    let some n ← g.getMatch y q | return none
    combineSubst m n
  match ← two a b p q with
  | some r => return some r
  | none => two a b q p

/-- Match all arguments of an AC operation. -/
partial def Engine.matchAC (g : Engine) (o : Op) (data pats : Array TermId) : M (Option Subst) := do
  let s := g.s
  if pats.size == 2 && data.size ≥ 2 then
    if data.size == 2 then return ← g.matchBoth data[0]! data[1]! pats[0]! pats[1]!
    let (p1, p2) := if (← getT pats[1]!).isVar then (pats[1]!, pats[0]!) else (pats[0]!, pats[1]!)
    let .var v := (← getT p1).head | return none
    if ← eqT p1 p2 then
      -- the pattern `X + X`: pair up the arguments
      let mut one : Array TermId := #[]
      let mut two : Array TermId := #[]
      for t in data do
        match ← one.findIdxM? (eqT t) with
        | some j => two := two.push t; one := one.eraseIdxIfInBounds j
        | none => one := one.push t
      if !one.isEmpty then return none
      let mut t := two[0]!
      for x in two.extract 1 two.size do t ← mkT s o #[t, x]
      return some #[(v, t)]
    for i in [0:data.size] do
      if let some r ← g.getMatch data[i]! p2 then
        let t ← need (← joinPieces s o (data.eraseIdxIfInBounds i).toList)
        match r.byEq? v with
        | none => return some (r.put v t)
        | some u => if ← eqS s u t then return some r
    return none
  else if pats.size > 2 && data.size == pats.size then
    let p0 := pats[0]!
    if let .var v := (← getT p0).head then
      if ← pats.allM (eqT p0) then
        if ← data.allM (eqT data[0]!) then return some #[(v, data[0]!)]
        return none
    g.matchEach pats.toList data fun s => return some s
  else return none

/-- Assign the arguments one by one to the patterns, first success. -/
partial def Engine.matchEach (g : Engine) (pats : List TermId) (data : Array TermId)
    (k : Subst → M (Option Subst)) : M (Option Subst) := do
  match pats with
  | [] => k #[]
  | p :: ps =>
    for i in [0:data.size] do
      if let some m ← g.getMatch data[i]! p then
        let r ← g.matchEach ps (data.eraseIdxIfInBounds i) fun r => do
          match ← combineSubst r m with
          | some c => k c
          | none => return none
        if r.isSome then return r
    return none

partial def Engine.allMatches (g : Engine) (t p : TermId) : M (Array Subst) := do
  let s := g.s
  let d ← getT t
  let dp ← getT p
  match dp.head with
  | .var v =>
    if !(d.sort == dp.sort || s.isSub d.sort dp.sort) then return #[]
    return (← g.bindVar v dp.sort t d).toArray
  | .op q =>
    let .op o := d.head | return #[]
    if !(o == q || s.opLess o q) then return #[]
    let a ← getAttr o
    let ok ← if o.res.isHidden && (a.assoc || a.comm) then allBehavioral dp.parent else pure true
    if ok && a.assoc then
      let out ← IO.mkRef (#[] : Array Subst)
      discard <| tryOpt do
        let data := (← assocSubsG s t o).toList
        let pats ← assocSubsG s p q
        for c in ← if a.comm then splitsAC s o data pats.toList else splitsA s o data pats.toList do
          let mut l := []
          for j in [0:pats.size] do
            let m ← g.allMatches (← need c[j]!) pats[j]!
            if m.isEmpty then l := []; break
            l := m :: l
          if !l.isEmpty then
            let m ← combineAll l.reverse
            out.modify (· ++ m)
      return ← out.get
    let ks ← subsOf d
    let ps ← subsOf dp
    if ok && a.comm then
      let x ← combineAll [← g.allMatches ks[0]! ps[0]!, ← g.allMatches ks[1]! ps[1]!]
      let y ← combineAll [← g.allMatches ks[0]! ps[1]!, ← g.allMatches ks[1]! ps[0]!]
      return x ++ y
    if ps.isEmpty then return #[#[]]
    let mut l := []
    for i in [0:ks.size] do l := (← g.allMatches ks[i]! ps[i]!) :: l
    combineAll l.reverse

/-- Match the pattern with some of the arguments of an AC term. -/
partial def Engine.partAC (g : Engine) (t p : TermId) : M (Option PartMatch) := do
  let s := g.s
  let (.op o, .op q) := ((← getT t).head, (← getT p).head) | return none
  if o != q then return none
  let r ← tryOpt do
    let data ← assocSubsG s t o
    let pats ← assocSubsG s p o
    if pats.size == 2 then
      if let .var v := (← getT pats[0]!).head then
        if ← eqT pats[0]! pats[1]! then
          for i in [0:data.size] do
            for j in [i+1:data.size] do
              if ← eqT data[i]! data[j]! then
                return some { subst := #[(v, data[i]!)]
                              rest := (data.eraseIdxIfInBounds j).eraseIdxIfInBounds i }
    let mut cands : Array (TermId × IO.Ref (Array (TermId × Subst))) := #[]
    let mut count : Array (Array TermId) := Array.replicate (data.size + 1) #[]
    for p in pats do
      let mut l := #[]
      for x in data do
        if let some m ← g.getMatch x p then l := l.push (x, m)
      cands := cands.push (p, ← IO.mkRef l)
      count := count.modify l.size (·.push p)
    let left ← IO.mkRef data
    let some r ← g.dispatch (← IO.mkRef count) cands left #[] | return none
    return some { subst := r, rest := ← left.get }
  return r.join

/-- Assign the pattern with the fewest candidates first. -/
partial def Engine.dispatch (g : Engine) (count : IO.Ref (Array (Array TermId)))
    (cands : Array (TermId × IO.Ref (Array (TermId × Subst)))) (left : IO.Ref (Array TermId))
    (ref : Subst) : M (Option Subst) := do
  let c ← count.get
  if !c[0]!.isEmpty then return none
  let some i := c.findIdx? (!·.isEmpty) | return some #[]
  let pat := c[i]![0]!
  count.modify fun c => c.modify i (·.eraseIdxIfInBounds 0)
  let some (_, mine) := cands.find? (·.1 == pat) | return none
  let others := cands.filter (·.1 != pat)
  for (t, m) in ← mine.get do
    let some mid ← mergeSubst ref m | continue
    if let some k ← (← left.get).findIdxM? (fun x => eqT t x) then
      left.modify (·.eraseIdxIfInBounds k)
    for (p, l) in others do
      let cs ← l.get
      if let some k ← cs.findIdxM? (fun x => eqT t x.1) then
        count.modify fun c =>
          let c := c.modify cs.size (·.erase p)
          c.modify (cs.size - 1) (·.push p)
        l.set (cs.eraseIdxIfInBounds k)
    if let some r ← g.dispatch count others left mid then
      if let some r ← mergeSubst r m Subst.byId? then return some r
    left.modify (·.push t)
  return none

/-- Match the pattern with consecutive arguments of an associative term. -/
partial def Engine.partA (g : Engine) (t p : TermId) : M (Option PartMatch) := do
  let s := g.s
  let (.op o, .op q) := ((← getT t).head, (← getT p).head) | return none
  if !(o == q || s.opLess o q) then return none
  let r ← tryOpt do
    let data ← assocSubsG s t o
    let pats ← assocSubsG s p q
    for i in [0:data.size + 1 - pats.size] do
      let mut r : Option Subst := some #[]
      for j in [0:pats.size] do
        let some cur := r | break
        r ← match ← g.getMatch data[i+j]! pats[j]! with
          | none => pure none
          | some m => mergeSubst cur m Subst.byId?
      if let some h := r then
        return some { subst := h
                      before := ← joinPieces s o (data.extract 0 i).toList
                      after := ← joinPieces s o (data.extract (i + pats.size) data.size).toList }
    -- longer pieces, strictly inside of the term
    for i in [0:data.size] do
      for j in [i + pats.size:data.size] do
        for l in ← windowSplits s o (data.extract i j).toList pats.toList do
          let r ← tryOpt do
            let mut r : Option Subst := some #[]
            for (x, p) in l.zip pats.toList do
              let some cur := r | break
              r ← match ← g.getMatch x p with
                | none => pure none
                | some m => mergeSubst cur m Subst.byId?
            match r with
            | none => return none
            | some h =>
              let before ← foldOp s o (data.extract 0 i).toList none
              let after ← foldOp s o (data.extract j data.size).toList none
              return some { subst := h, before := some before, after := some after : PartMatch }
          if let some (some r) := r then return some r
    return none
  return r.join

/-- Reduce to normal form. -/
partial def Engine.reduce (g : Engine) (t : TermId) : M TermId := do
  let s := g.s
  let n := (← getSt).depth
  if n > (← getSt).maxDepth then
    fail .overflow "stack overflow, there might have an infinite reduction."
  modSt fun x => { x with depth := n + 1 }
  let idx ← strT t
  let mut r := t
  if let some c := (← (← read).cache.get)[idx]? then
    let a := (← getT c).sort
    let b := (← getT t).sort
    if a == b || s.lessSort a b || s.lessSort b a then
      modT c fun d => { d with parent := none }
      r := c
      recBuiltin "seen" t c
  let next (r : TermId) : M (Option Redex) := do
    match ← g.redex r 0 with
    | some x => return some x
    | none => g.special r 0
  let mut x ← next r
  let changed := x.isSome
  if x.isNone then
    let y ← simplify s r
    recBuiltin "builtin" r y
    r := y
    x ← next r
  repeat
    let some rx := x | break
    r ← g.step r rx
    g.resort r
    recWhole r
    x ← next r
    if x.isNone then
      let y ← simplify s r
      recBuiltin "builtin" r y
      r := y
      x ← next r
  if changed then
    let c ← read
    if (← c.cacheSize.get) > 100000 then
      c.cache.set {}
      c.cacheSize.set 0
    if idx.length < 300 then
      let len := (← strT r).length
      c.cache.modify (·.insert idx r)
      c.cacheSize.modify (· + len)
  modSt fun x => { x with depth := n }
  return r

/-- Lower the sort of a term by equations for retracts. -/
partial def Engine.resort (g : Engine) (t : TermId) : M Unit := do
  let s := g.s
  for e in g.retracts do
    let ld ← getT e.left
    let .op o := ld.head | continue
    let l := (← subsOf ld)[0]!
    let so := (← getT t).sort
    if !(s.isSub so o.res) && s.isSub so o.args[0]! && (← getT l).isVar then
      if let some h ← g.getMatch t l then
        if let some c := e.cond then
          let c ← g.reduce (← substT s h c)
          if ← topIs c keyTrue then modT t fun d => { d with sort := o.res }

partial def Engine.say (_ : Engine) (l : List String) : M Unit := do
  let st ← getSt
  if st.trace && !st.turnoff2Eq then for x in l do putLn x

partial def Engine.isTracing (_ : Engine) : M Bool := do
  let st ← getSt
  return st.trace && !st.turnoff2Eq

/-- Put the new term in its place and rebuild the terms above. -/
partial def Engine.step (g : Engine) (t : TermId) (r : Redex) : M TermId := do
  let line := "................................"
  let tr ← g.isTracing
  if tr then
    putLn s!"rewrite target: {← strT t}"
    putLn s!"rewrite point: {← strT r.point}"
  let done (r : TermId) : M TermId := do
    if tr then putLn s!"result: {← strT r}"; putLn line
    return r
  modT r.term fun d => { d with nocheck := true }
  let some p := (← getT r.point).parent | return ← done r.term
  setKid p r.pos r.term
  modT r.term fun d => { d with parent := some p }
  let mut cur := some p
  repeat
    let some c := cur | break
    let d ← getT c
    let .op o := d.head | break
    let some res ← minimumTerm g.s o d.subs | return ← done t
    match d.parent with
    | none => return ← done res
    | some q =>
      if let some i := (← kids q).findIdx? (· == c) then
        setKid q i res
        modT res fun d => { d with parent := some q }
      cur := some q
  done t

/-- A copy without parent that shares the subterms. -/
partial def Engine.localCopy (_ : Engine) (t : TermId) : M TermId := do
  allocT { ← getT t with parent := none }

/-- Is the hidden term below an operation that is not congruent? -/
partial def Engine.blocked (_ : Engine) (d : TermData) : M Bool := do
  if !d.sort.isHidden then return false
  let mut cur := d.parent
  repeat
    let some p := cur | return false
    let pd ← getT p
    if !pd.sort.isHidden then return false
    if let .op o := pd.head then
      if !(← getAttr o).behavioral then return true
    cur := pd.parent
  return false

/-- The first redex, from the top down unless a strategy says otherwise. -/
partial def Engine.redex (g : Engine) (t : TermId) (pos : Nat) : M (Option Redex) := do
  let s := g.s
  let d ← getT t
  if d.nocheck || d.nogcheck then return none
  let .op o := d.head | return none
  let ks ← subsOf d
  let mark ← if o.key == keyMetaEq || o.key == keyMetaNeq then recOpen "compare" t else pure none
  let new (r : TermId) : M (Option Redex) := do
    recClose mark r
    return some { point := t, term := r, pos }
  if o.key == keyMetaEq then
    let a ← g.reduce (← g.localCopy ks[0]!)
    let b ← g.reduce (← g.localCopy ks[1]!)
    if ← eqS s a b then return ← new (← boolConst s true)
    let st ← getSt
    if st.turnoff2Eq then
      if (← isGround a) && (← isGround b) then recDrop mark; return none
      if (← getT a).sort == boolSort then
        if st.turnoff3Eq then recDrop mark; return none
        return ← new (← boolConst s false)
      if (← eqT a ks[0]!) && (← eqT b ks[1]!) then recDrop mark; return none
      return ← new (← mkT s o #[a, b])
    return ← new (← boolConst s false)
  if o.key == keyMetaNeq then
    let a ← g.reduce (← g.localCopy ks[0]!)
    let b ← g.reduce (← g.localCopy ks[1]!)
    if ← eqT a b then return ← new (← boolConst s false)
    if !(← getSt).turnoff2Eq || ((← isGround a) && (← isGround b)) then
      return ← new (← boolConst s true)
    recDrop mark
    return none
  if o.key == keyIdEq then return ← new (← boolConst s (← eqT ks[0]! ks[1]!))
  if o.key == keyIdNeq then return ← new (← boolConst s (!(← eqT ks[0]! ks[1]!)))
  if o.name.startsWith "~" && (← o.isSys) then
    if o.key == keySort || o.key == keyFinalSort then
      let k ← if o.key == keySort then pure ks[0]! else g.reduce ks[0]!
      return ← new (← mk0 (← newOp ("'" ++ (← getT k).sort.name) #[] idSort (some idSort.mod)))
    if o.key == keySetsort then
      if let .op n := (← getT ks[0]!).head then
        if let some want := (s.sortNamed n.name)[0]? then
          if let some r ← tryOpt (copyT (some s) ks[1]!) then
            if let some x := castSort s (← getT r).sort want then
              modT r fun d => { d with sort := x }
            return ← new r
  if ← g.blocked d then
    for i in [0:ks.size] do
      if !(← getT ks[i]!).isVar then
        if let some r ← g.redex ks[i]! i then return some r
    modT t fun d => { d with nogcheck := true }
    return none
  let a ← getAttr o
  if let some st := a.strategy then
    let mut ahead := false
    for i in st do
      if i == 0 then ahead := true; break
      if i > 0 && i.toNat ≤ o.arity then
        let k := ks[i.toNat - 1]!
        if !(← getT k).isVar then
          modT k fun d => { d with parent := some t }
          if let some r ← g.redex k (i.toNat - 1) then return some r
    if !ahead then return none
  for e in g.rulesFor o.name do
    if let some r ← g.tryRule e t pos then return some r
  if a.strategy.isNone then
    for i in [0:ks.size] do
      if !(← getT ks[i]!).isVar then
        modT ks[i]! fun d => { d with parent := some t }
        if let some r ← g.redex ks[i]! i then return some r
    modT t fun d => { d with nogcheck := true }
  return none

/-- Does the condition hold after the substitution? -/
partial def Engine.holds (g : Engine) (c : Option TermId) (h : Subst) (copy : Bool) : M Bool := do
  let some c := c | return true
  let c ← substT g.s h c
  let c ← if copy then copyT (some g.s) c else pure c
  return (← boolValue (← g.reduce c)) == 1

partial def Engine.tryRule (g : Engine) (e : Equation) (t : TermId) (pos : Nat) : M (Option Redex) := do
  let s := g.s
  let some h ← g.getMatch t e.left | return none
  let mark ← recOpen "eq" t
  recRule mark e h
  if !(← g.holds e.cond h true) then recDrop mark; return none
  let some right ← tryOpt (substT s h e.right) | recDrop mark; return none
  let rd ← getT right
  let mut right := right
  if let .op o := rd.head then
    let m ← match ← minimumTerm s o rd.subs with
      | some m => pure m
      | none => mkShared (some s) o rd.subs
    let ms := (← getT m).sort
    if s.isSub rd.sort ms || !(s.isSub ms rd.sort) then modT m fun d => { d with sort := rd.sort }
    right := m
  let line := "................................"
  let tr ← g.isTracing
  let use : M String := do
    let x ← eqnStr e
    return "use: " ++ (if e.name.isSome then x.trim else (x.drop 3).trim)
  let input ← strT t
  let rs ← strT right
  if (← eqT right t) && (← getT right).sort == (← getT t).sort then
    if tr then
      g.say ["warning: non-termination corrected", s!"rewrite target: {input}", ← use,
             s!"result: {rs}", s!"take {rs} as normal form", line]
    modSt fun s => { s with nonterm := true }
    recDrop mark
    return none
  let steps := (← read).steps
  if let some (_, x) := (← steps.get).find? (·.1 == rs) then
    if x == input then
      g.resort t
      if tr then
        g.say ["warning: non-termination corrected", s!"rewrite target: {input}", ← use, s!"result: {rs}",
               s!"{rs} is already rewritten to {input}, take {input} as normal form", line]
      modSt fun s => { s with nonterm := true }
      recDrop mark
      return none
  if tr then g.say [s!"rewrite target: {input}", ← use, s!"result: {rs}", line]
  steps.modify fun m =>
    let m := if m.size > 2 then #[] else m
    match m.findIdx? (·.1 == input) with
    | some i => m.set! i (input, rs)
    | none => m.push (input, rs)
  let so := (← getT right).sort
  countRewrite
  recRight mark right
  let r ← g.reduce right
  recClose mark r
  if s.lessSort so (← getT r).sort then modT r fun d => { d with sort := so }
  return some { point := t, term := r, pos }

/-- A redex that is only a part of the arguments of an A or AC operation. -/
partial def Engine.special (g : Engine) (t : TermId) (pos : Nat) : M (Option Redex) := do
  let s := g.s
  let d ← getT t
  if d.nocheck || d.noscheck then return none
  let .op o := d.head | return none
  let ks ← subsOf d
  if ← g.blocked d then
    for i in [0:ks.size] do
      if !(← getT ks[i]!).isVar then
        if let some r ← g.special ks[i]! i then return some r
    modT t fun d => { d with nogcheck := true }
    return none
  let a ← getAttr o
  let rebuild (r : TermId) : M TermId := do
    let rd ← getT r
    match rd.head with
    | .op p => return (← tryOpt (mkShared (some s) p rd.subs)).getD r
    | _ => return r
  let finish (mark : Option Nat) (r : TermId) : M (Option Redex) := do
    countRewrite
    recRight mark r
    let r ← g.reduce r
    recClose mark r
    return some { point := t, term := r, pos }
  if a.comm && a.assoc then
    for e in g.rulesFor o.name do
      let some m ← g.partAC t e.left | continue
      let rest ← if m.rest.isEmpty then pure none else some <$> foldOp s o m.rest.toList none
      let mark ← recOpen "eq" t
      recRule mark e m.subst
      if !(← g.holds e.cond m.subst false) then recDrop mark; continue
      let mut r ← rebuild (← substT s m.subst e.right)
      if (← getT r).op?.isSome then
        if let some x := rest then
          let sid ← newSubs #[r, x]
          r ← match ← minimumTerm s o sid with
            | some y => pure y
            | none => recDrop mark; return none
      if ← eqT r t then recDrop mark; continue
      return ← finish mark r
  else if a.comm then
    for e in g.rulesFor o.name do
      let some h ← g.swapped t e.left | continue
      let mark ← recOpen "eq" t
      recRule mark e h
      if !(← g.holds e.cond h false) then recDrop mark; continue
      let r ← rebuild (← substT s h e.right)
      return ← finish mark r
  else if a.assoc then
    for e in g.rulesFor o.name do
      let some m ← g.partA t e.left | continue
      let mark ← recOpen "eq" t
      recRule mark e m.subst
      if !(← g.holds e.cond m.subst false) then recDrop mark; continue
      let r ← substT s m.subst e.right
      if ← eqT r t then recDrop mark; continue
      let mut r := some (← rebuild r)
      if let some b := m.before then r ← joinPiece s o (some b) r
      if let some b := m.after then r ← joinPiece s o r (some b)
      return ← finish mark (← need r)
  for i in [0:ks.size] do
    if !(← getT ks[i]!).isVar then
      if let some r ← g.special ks[i]! i then return some r
  return none

/-- `getCommuntativeMatch`: the arguments in the other order. -/
partial def Engine.swapped (g : Engine) (t p : TermId) : M (Option Subst) := do
  let dt ← getT t
  let dp ← getT p
  let (.op o, .op q) := (dt.head, dp.head) | return none
  if o != q then return none
  let ks ← subsOf dt
  let ps ← subsOf dp
  let a ← g.getMatch ks[0]! ps[1]!
  let b ← g.getMatch ks[1]! ps[0]!
  match a, b with
  | some a, some b => mergeSubst a b
  | _, _ => return none
end

@[export bobj_normal_form]
def normalFormImpl (m : ModId) (t : TermId) : M TermId := do
  let g ← Engine.new m
  g.reduce t

/-! ## Applying single equations -/

inductive SelKind | range (b e : Nat) | seq (l : List Nat) | top | within | sub (l : List Nat)
  deriving Inhabited

/-- A selected occurrence; the head of the list is taken first. -/
abbrev Selection := List SelKind

def SelKind.str : SelKind → String
  | .range b e => if b < e then s!"[{b}..{e}]" else s!"[{b}]"
  | .seq l => s!"({" ".intercalate (l.map toString)})"
  | .sub l => s!"\{{",".intercalate (l.map fun i => toString (i+1))}}"
  | .top => "top"
  | .within => "within term"

def selStr (s : Selection) : String := " of ".intercalate (s.reverse.map SelKind.str)

structure Selected where
  top : TermId
  sel : TermId
  pos : Option Nat

private def cantApply : String := "the equation can't be applied"

partial def Engine.select (g : Engine) (t : TermId) (sel : Selection) : M (Option Selected) := do
  let s := g.s
  let d ← getT t
  let k := sel.head?.getD .top
  let opName := match d.head with | .op o => s!"found {o.cleanName}" | .var v => s!"found a variable var {v.name} : {v.sort.name}"
  let r ← match k with
    | .top => pure (some { top := t, sel := t, pos := none : Selected })
    | .within => pure none
    | .range b e =>
      let .op o := d.head | fail .term s!"expect an associative operator, but {opName}"
      if !(← getAttr o).assoc then fail .term s!"expect an associative operator, but {opName}"
      let l := (← assocSubsG s t o).toList
      if b < 1 || e > l.length || e < b then fail .term "incorrect selection range"
      let before := l.take (b-1)
      let after := l.drop e
      let mid ← foldOp s o ((l.drop (b-1)).take (e+1-b)) none
      if before.isEmpty && after.isEmpty then
        modT mid fun x => { x with parent := d.parent }
        pure (some { top := mid, sel := mid, pos := none })
      else
        let mut top := mid
        if !before.isEmpty then top ← mkT s o #[← foldOp s o before none, mid]
        top ← foldOp s o after (some top)
        pure (some { top, sel := mid, pos := some (if before.isEmpty then 0 else 1) })
    | .seq l =>
      let mut x := t
      for i in l do
        let ks ← kids x
        if i < 1 || i > ks.size then fail .term "can't select specified term"
        x := ks[i-1]!
      pure (some { top := t, sel := x
                   pos := if (← getT x).parent.isSome then l.getLast?.map (· - 1) else none })
    | .sub is =>
      let .op o := d.head | fail .term s!"expect an associative and commutative operator, but {opName}"
      let a ← getAttr o
      if !(a.assoc && a.comm) then
        fail .term s!"expect an associative and commutative operator, but {opName}"
      let l ← assocSubsG s t o
      if is.any (· ≥ l.size) then fail .term "incorrect selection range"
      let mid ← foldOp s o (is.map fun i => l[i]!) none
      let rest := (List.range l.size).filter (!is.contains ·) |>.map fun i => l[i]!
      let top ← foldOp s o rest (some mid)
      if rest.isEmpty then modT mid fun x => { x with parent := d.parent }
      pure (some { top, sel := mid, pos := if rest.isEmpty then none else some 0 })
  match r, sel with
  | some r, _ :: next@(_ :: _) =>
    match ← g.select r.sel next with
    | none => return none
    | some n =>
      match r.pos with
      | some p =>
        if let some q := (← getT r.sel).parent then
          setKid q p n.top
          modT n.top fun d => { d with parent := some q }
        return some { top := r.top, sel := n.sel, pos := n.pos <|> some p }
      | none => return some n
  | r, _ => return r

/-- Replace the selected part, recording a retract when the sort gets larger. -/
def Engine.replaceAt (g : Engine) (r : Selected) (new : TermId) : M TermId := do
  let some pos := r.pos | return new
  let some p := (← getT r.sel).parent | return new
  setKid p pos new
  modT new fun d => { d with parent := some p }
  let .op o := (← getT p).head | return r.top
  let want := o.args[pos]!
  let so := (← getT new).sort
  if !(g.s.isSub so want) && g.s.isSub want so then
    modT p fun d => { d with retract := d.retract.set! pos (some want) }
  return r.top

/-- The right side after a match, and the condition if it is still open. -/
private def Engine.instantiate (g : Engine) (h : Subst) (right : TermId) (cond : Option TermId) :
    M (TermId × Option TermId) := do
  let s := g.s
  let mut shift := none
  if let some c := cond then
    let c ← substT s h c
    if (← boolValue c) != 1 then shift := some c
  let r ← substT s h right
  let rd ← getT r
  let r ← match rd.head with
    | .op o => match ← minimumTerm s o rd.subs with
      | some m => pure m
      | none => mkShared (some s) o rd.subs
    | _ => pure r
  return (r, shift)

/-- Match at the top of a term, using part of an A or AC term if necessary. -/
private def Engine.rewriteTop (g : Engine) (t left right : TermId) (cond : Option TermId) :
    M (Option (TermId × Option TermId)) := do
  let s := g.s
  if let some h ← g.getMatch t left then return some (← g.instantiate h right cond)
  let .op o := (← getT t).head | return none
  let a ← getAttr o
  if a.assoc && a.comm then
    let some m ← g.partAC t left | return none
    let (r, c) ← g.instantiate m.subst right cond
    return some (← foldOp s o m.rest.toList (some r), c)
  if a.assoc then
    let some m ← g.partA t left | return none
    let (r, c) ← g.instantiate m.subst right cond
    let r ← match m.before with | some b => mkT s o #[b, r] | none => pure r
    let r ← match m.after with | some b => mkT s o #[r, b] | none => pure r
    return some (r, c)
  return none

private def Engine.checkCongruent (g : Engine) (t : TermId) (pre : String) : M Unit := do
  let _ := g
  let d ← getT t
  if !d.sort.isHidden then return
  let mut cur := d.parent
  repeat
    let some p := cur | break
    let pd ← getT p
    if !pd.sort.isHidden then break
    if let .op o := pd.head then
      if !(← getAttr o).behavioral then fail .term s!"{pre} since {o.cleanName} is not congruent"
    cur := pd.parent

/-- Apply once, at the first possible place. -/
partial def Engine.reduceBy (g : Engine) (t left right : TermId) (cond : Option TermId) : M TermId := do
  g.checkCongruent t "the term can't be reduce"
  if let some (r, c) ← g.rewriteTop t left right cond then
    if c.isSome then modT r fun d => { d with cond := c }
    return r
  let d ← getT t
  if let .op o := d.head then
    let ks ← subsOf d
    for i in [0:ks.size] do
      if let some r ← tryOpt (g.reduceBy ks[i]! left right cond) then
        let c := (← getT r).cond
        modT r fun d => { d with cond := none }
        let t ← mkT g.s o (ks.set! i r)
        if c.isSome then modT t fun d => { d with cond := c }
        return t
  fail .term cantApply

/-- `subst(term, map)`: an empty substitution keeps the term itself. -/
private def Engine.inst (g : Engine) (h : Subst) (t : TermId) : M TermId :=
  if h.isEmpty then return t else substT g.s h t

def Engine.apply (g : Engine) (t : TermId) (e : Equation) (rev : Bool) (sel : Selection)
    (h : Subst) : M TermId := do
  let r ← g.select t sel
  let l ← g.inst h (if rev then e.right else e.left)
  let rt ← g.inst h (if rev then e.left else e.right)
  let c ← e.cond.mapM fun c => do g.inst h (← copyT (some g.s) c)
  match r with
  | some r =>
    g.checkCongruent r.sel "the equation can't be applied at the specified position"
    match ← g.rewriteTop r.sel l rt c with
    | some (x, c) =>
      let out ← g.replaceAt r x
      if c.isSome then modT out fun d => { d with cond := c }
      return out
    | none =>
      let .op o := (← getT r.sel).head | fail .term cantApply
      if (← getAttr o).assoc then
        fail .term "the equation can't be applied at the specified position"
      fail .term cantApply
  | none =>
    if sel matches [.within] then g.reduceBy t l rt c
    else fail .term cantApply

def Engine.reduceAt (g : Engine) (t : TermId) (sel : Selection) : M TermId := do
  if sel matches [.within] then return ← g.reduce t
  let some r ← g.select t sel | fail .term "can't apply reduction."
  let x ← g.reduce r.sel
  g.replaceAt r x

end Bobj
