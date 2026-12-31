import Bobj.Base

/-! # Signatures: sorts, subsorts, operations and tokens of a module -/

namespace Bobj

namespace Op
/-- `op` is an overloaded version of `o` with larger sorts. -/
def lessS (o : Op) (subs : SubS) (op : Op) : Bool := Id.run do
  let same := Id.run do
    if o.prod.size == op.prod.size then
      for i in [0:o.prod.size] do
        match o.prod[i]!, op.prod[i]! with
        | .str a, .str b => if a.trim != b.trim then return false
        | .sort _, .sort _ => pure ()
        | _, _ => return false
      return true
    else if op.arity == 1 && o.arity == 1 then
      return o.name == op.name ++ " _" || op.name.startsWith (o.name ++ " _")
    else return false
  if !same || o.arity != op.arity then return false
  let less (a b : Srt) := subs.isSub b a
  if o.arity == 0 then return less o.res op.res
  let mut lt := false
  for i in [0:o.arity] do
    let a := o.args[i]!
    let b := op.args[i]!
    if a == b || less a b then lt := lt || less a b
    else return false
  if lt then return o.res == op.res || less o.res op.res
  else return less o.res op.res
end Op

namespace ModData
variable (s : ModData)

def hasSort (x : Srt) : Bool := s.sorts.contains x
def hasSysSort (x : Srt) : Bool := s.sorts.any fun y => y == x && y.sys
def hasOp (o : Op) : Bool := s.ops.contains o
def varsOn (x : Srt) : Array Var := s.vars.filter (·.sort == x)
def isSub (child parent : Srt) : Bool := child == parent || s.subs.isSub parent child
def lessSort (child parent : Srt) : Bool := s.subs.isSub parent child
def canApply (a b : Srt) : Option Srt := s.subs.canApply a b
def opLess (a b : Op) : Bool := a.lessS s.subs b

def opsBy (args : Array Srt) (res : Srt) : Array Op :=
  s.ops.filter fun o => o.arity == args.size && s.isSub o.res res && o.args == args

/-- Does `nm` spell the operation `o`, with `_` for the arguments? -/
def spells (o : Op) (nm : String) : Bool := Id.run do
  let mut n := nm
  let k := o.prod.size
  for j in [0:k] do
    match o.prod[j]! with
    | .sort _ =>
      if n.startsWith "_" then n := (n.drop 1).trim
      else if n == "" && j + 1 == k then pure ()
      else return false
    | .str p =>
      if n.startsWith (p ++ " ") || n.startsWith (p ++ "_") then n := (n.drop p.length).trim
      else if j + 2 == k && n == p then n := ""
      else return false
  return n.trim == ""

def opsNamed (nm : String) : Array Op := s.ops.filter fun o => o.name == nm || spells o nm
def consts : Array Op := s.ops.filter (·.isConst)
def constsNamed (nm : String) : Array Op := s.ops.filter fun o => o.isConst && o.name == nm

def hasOperation (nm : String) (args : Array Srt) (res : Srt) : Bool :=
  let nm := normalizeOp nm
  s.ops.any fun o => o.name == nm && o.res == res && o.args == args

def superSort (a b : Srt) : Option Srt := Id.run do
  let mut r : Option Srt := none
  for t in s.sorts do
    if s.isSub a t && s.isSub b t then
      match r with
      | none => r := some t
      | some x => if s.isSub t x then r := some t
  return r

def commonSub (a b : Srt) : Bool := s.sorts.any fun t => s.isSub t a && s.isSub t b
def commonSuper (a b : Srt) : Bool :=
  s.sorts.any fun t => t != univSort && s.isSub a t && s.isSub b t

def sortNamed (n : String) : Array Srt := s.sorts.filter (·.name == n)
def uniqueName (x : Srt) : Bool := (s.sorts.filter (·.name == x.name)).size == 1
def sortStr (x : Srt) : String := if s.uniqueName x then x.name else x.name ++ "." ++ x.mod.str

def principal : Srt :=
  let f := s.sorts[0]?.getD default
  if f == boolSort && f.sys && s.sorts.size > 2 then s.sorts[2]! else f

def directSupers (x : Srt) : Array Srt := Id.run do
  let mut l : Array Srt := #[]
  for t in s.sorts do
    if t != univSort && t != x && s.isSub x t then
      let b := l.filter fun y => s.isSub y t
      l := if b.isEmpty then #[t] else b
  return l

def directSubs (x : Srt) : Array Srt := Id.run do
  let mut l : Array Srt := #[]
  for t in (s.subs.kids? x).getD #[] do
    let b := l.filter fun y => !s.isSub y t && s.isSub t y
    l := if b.isEmpty then #[t] else b
  return l

def hasToken (t : String) : Bool := t == "=" || s.tokens.contains t

/-- Insert into the token list, which is sorted by decreasing length. -/
def addTok (t : String) : ModData :=
  if s.tokens.contains t then s else
  match s.tokens.findIdx? fun u => u.length < t.length with
  | some i => { s with tokens := (s.tokens.extract 0 i).push t ++ s.tokens.extract i s.tokens.size }
  | none => { s with tokens := s.tokens.push t }

def addModTokens (m : MName) : ModData :=
  match m.node with | .atom a _ => s.addTok a | _ => s

/-- Split a run of characters into tokens of the signature. -/
partial def decompose (st : String) : Option String :=
  if st.trim.isEmpty then some "" else
  if st.startsWith "(" || st.startsWith ")" || st.startsWith "," then
    if st.length > 1 then (decompose (st.drop 1)).map fun t => st.take 1 ++ " " ++ t
    else some st
  else
    let r := match s.tokens.find? fun t => st.startsWith t with
      | some t => (decompose (st.drop t.length)).map fun r => t ++ " " ++ r
      | none => match parseInt? st with
        | some n =>
          if (n ≥ 0 && s.hasSysSort (.new "Nat" (.atom "NAT")))
            || (n < 0 && s.hasSysSort (.new "Int" (.atom "INT"))) then some (st ++ " ") else none
        | none => none
    match r with
    | some r => some r
    | none =>
      if st.startsWith "." then
        let u := st.drop 1
        some (". " ++ ((decompose u).getD u))
      else none

def sysSortNamed (n : String) (m : String) : Bool := s.hasSysSort (.new n (.atom m))

/-- `toString(Operation)` -/
def opStr (o : Op) : M String := do
  let a ← getAttr o
  let mut r := "op " ++ o.name ++ " :"
  for x in o.args do r := r ++ " " ++ s.sortStr x
  r := r ++ " -> " ++ s.sortStr o.res ++ " "
  let mut t := ""
  if a.assoc then t := t ++ "assoc "
  if a.comm then t := t ++ "comm "
  if a.idem then t := t ++ "idem "
  if let some i := a.id then t := t ++ s!"idr: {i.name} "
  if !a.behavioral then t := t ++ "ncong "
  if a.prio != 0 && a.prio != 2147483647 then t := t ++ s!"prec {a.prio} "
  if let some g := a.gather then t := t ++ s!"gather({", ".intercalate g.toList}) "
  if let some g := a.strategy then
    t := t ++ s!"strat ({", ".intercalate (g.toList.map toString)}) "
  return if t.isEmpty then r else r ++ "[" ++ t.dropRight 1 ++ "] "

def varStr (v : Var) : String := s!"var {v.name} : {s.sortStr v.sort}"

end ModData

/-! ## Building signatures -/

def addSort (m : ModId) (x : Srt) : M Unit := modMod m fun s =>
  if s.hasSort x then s
  else if s.params > 1 && s.params == s.sorts.size then
    { s with sorts := (s.sorts.extract 0 2).push x ++ s.sorts.extract 2 s.sorts.size }
  else { s with sorts := s.sorts.push x }

def addVar (m : ModId) (v : Var) : M Unit := do
  if !(← getMod m).hasSort v.sort then
    fail .sig s!"Variable {v.name} has an unknown sort: {v.sort.name}"
  modMod m fun s =>
    let s := { s with vars := s.vars.push v }.addTok v.name
    { s with firsts := s.firsts.push v.name, lasts := s.lasts.push v.name }

def sortText (x : Srt) : String := s!"sort {x.name}.{x.mod}"

def addSubsort (m : ModId) (parent child : Srt) : M Unit := do
  let s ← getMod m
  if !s.hasSort parent then fail .sig s!"Unknown sort: {parent.name}"
  if !s.hasSort child then fail .sig s!"Unknown sort: {child.name}"
  match s.subs.add parent child with
  | some r => modMod m fun s => { s with subs := r }
  | none => fail .sig s!"contradiction subsort: {parent.name} and {parent.name}"

def addSubsorts (m : ModId) (r : SubS) : M Unit := do
  for (p, v) in r.ents do for c in v do addSubsort m p c

/-! ### Attributes of operations -/

private def binArgs (o : Op) : M (Srt × Srt) := do
  if o.arity != 2 then fail .sig s!"Expect two arguments for {o.name}"
  return (o.args[0]!, o.args[1]!)

def setAssoc (o : Op) : M Unit := do
  let (a, b) ← binArgs o
  if a == o.res && b == o.res then modAttr o fun x => { x with assoc := true }
  else fail .sig "Inconsistent argument sorts for associativity"

def setAssocS (o : Op) (s : ModData) : M Unit := do
  let (a, b) ← binArgs o
  let ok (x : Srt) := s.isSub o.res x || s.isSub x o.res || s.commonSub o.res x
  if ok a && ok b then modAttr o fun x => { x with assoc := true }
  else fail .sig "Inconsistent argument sorts for associativity"

def setComm (o : Op) : M Unit := do
  let (a, b) ← binArgs o
  if a == b then modAttr o fun x => { x with comm := true }
  else fail .sig "Inconsistent argument sorts for communtativity"

def setCommS (o : Op) (s : ModData) : M Unit := do
  let (a, b) ← binArgs o
  if (s.superSort a b).isSome then modAttr o fun x => { x with comm := true }
  else fail .sig "Inconsistent argument sorts for communtativity"

def setIdem (o : Op) : M Unit := do
  let (a, b) ← binArgs o
  if a == b then modAttr o fun x => { x with idem := true }
  else fail .sig "Inconsistent argument sorts for idempotence"

def setIdentity (o i : Op) (s : ModData) : M Unit := do
  let (a, b) ← binArgs o
  if (s.isSub i.res a || s.isSub i.res b) && i.isConst then
    modAttr o fun x => { x with id := some i }
  else fail .sig "Inconsistent argument sorts for identity"

/-! ### Adding an operation -/

def getPool (i : Nat) : M (Array Op) := do return (← (← read).pools.get)[i]!

/-- The overloaded operations related to `o`, smallest first. -/
def compatOps (s : ModData) (o : Op) : M (Array Op) := do
  match s.compat[o.key]? with
  | some i => getPool i
  | none => return #[o]

/-- The rest of the pool after `o`, with the original's way of dropping entries. -/
def greaterCompat (s : ModData) (o : Op) : M (Array Op) := do
  let some i := s.compat[o.key]? | return #[]
  let mut p := (← getPool i).toList
  let mut i := 0
  while i < p.length do
    let t := p[i]!
    p := p.tail
    if t == o then break
    i := i + 1
  return p.toArray

private def pushNew (a : Array String) (t : Tok) : Array String :=
  match t with
  | .str x => if a.contains x.trim then a else a.push x.trim
  | .sort _ => a

def addOp (m : ModId) (o : Op) : M Unit := do
  let s ← getMod m
  for a in o.args.push o.res do
    if !s.hasSort a then fail .sig s!"Unknown sort: {sortText a}"
  if !s.hasOp o then
    if o.arity == 2 && !(← getAttr o).assoc then
      for x in s.opsNamed o.name do
        if s.opLess o x && (← getAttr x).assoc then
          setAssocS o s
          break
    -- the pool of compatible operations
    let rel := s.ops.find? fun t => t != o && (s.opLess t o || s.opLess o t)
    let pid ← match rel.bind fun t => s.compat[t.key]? with
      | some i =>
        (← read).pools.modify fun ps => ps.modify i fun p =>
          match p.findIdx? fun x => s.opLess o x with
          | some j => (p.extract 0 j).push o ++ p.extract j p.size
          | none => p.push o
        pure i
      | none => do pushRef (← read).pools #[o]
    let pool ← getPool pid
    modMod m fun s =>
      { s with ops := s.ops.push o, compat := pool.foldl (fun c x => c.insert x.key pid) s.compat }
    let s ← getMod m
    let at_ ← getAttr o
    if o.arity == 2 then
      if at_.id.isNone && at_.implicitId.isNone then
        for x in ← greaterCompat s o do
          if let some i := (← getAttr x).identity then
            if s.isSub i.res o.args[0]! || s.isSub i.res o.args[1]! then
              modAttr o fun a => { a with implicitId := some i }
      if let some i := at_.id then
        for t in s.ops do
          if s.opLess t o then
            let a ← getAttr t
            if a.id.isNone && a.implicitId.isNone
                && (s.isSub i.res t.args[0]! || s.isSub i.res t.args[1]!) then
              modAttr t fun a => { a with implicitId := some i }
    modMod m fun s =>
      (tokenize o.name fun c => isSp c || c == '_').foldl (fun s t => s.addTok t) s
  else
    let some old := s.ops.find? (· == o) | return
    let a ← getAttr o
    if a.assoc then modAttr old fun x => { x with assoc := true }
    else if a.comm then setComm old
    else if a.idem then setIdem old
  modMod m fun s => { s with
    firsts := pushNew s.firsts o.prod[0]!
    lasts := pushNew s.lasts o.prod.back!
    balanced := s.balanced && o.balanced }

def newMod (ty : Nat) (name : MName) : M ModId :=
  allocMod ({ ty, name : ModData }.addModTokens name)

end Bobj
