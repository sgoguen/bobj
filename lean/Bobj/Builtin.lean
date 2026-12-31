import Bobj.View

/-! # The built-in modules -/

namespace Bobj

/-- A system operation with a priority and the attributes `a` (associative)
and `c` (commutative). -/
private def sop (m : ModId) (name : String) (args : List Srt) (res : Srt) (prio : Nat := 0)
    (at' : String := "") : M Op := do
  let o ← newOp name args.toArray res (some (← modName m))
  if at'.contains 'a' then setAssoc o
  if at'.contains 'c' then setComm o
  modAttr o fun a => { a with info := sysDefault, prio := if prio == 0 then a.prio else prio }
  addOp m o
  return o

private def ssort (name : String) (m : ModId) (k : SKind := .plain) : M Srt := do
  let s := Srt.new name (← modName m) k sysDefault
  addSort m s
  return s

private def seq (m : ModId) (l r : TermId) (c : Option TermId := none) : M Unit := do
  pushEqn m (← newEqn l r c sysDefault)

private def sysMod (name : String) (ty : Nat := 0) : M ModId := newMod ty (.atom name)

def createTruthValue : M ModId := do
  let m ← sysMod "TRUTH-VALUE"
  addSort m boolSort
  discard <| sop m "true" [] boolSort
  discard <| sop m "false" [] boolSort
  return m

def createTruth : M ModId := do
  let m ← sysMod "TRUTH"
  protectedImport m (← createTruthValue)
  let t ← mk0 (← trueOp)
  let f ← mk0 (← falseOp)
  let b := boolSort
  let u ← ssort "Universal" m
  addSubsort m u b
  let eq ← sop m "_ == _" [u, u] b 2
  let x ← newVar "X" u
  addVar m x
  let x ← tVar x
  seq m (← mk0 eq #[x, x]) t
  discard <| sop m "_ =/= _" [u, u] b 2
  let i ← sop m "if_then_else_fi" [b, u, u] u
  let y ← newVar "Y" u
  addVar m y
  let y ← tVar y
  seq m (← mk0 i #[t, x, y]) x
  seq m (← mk0 i #[f, x, y]) y
  let c ← newVar "B" b
  addVar m c
  seq m (← mk0 i #[← tVar c, x, x]) x
  return m

def createBool : M ModId := do
  let m ← sysMod "BOOL"
  protectedImport m (← createTruth)
  let b := boolSort
  let t ← mk0 (← trueOp)
  let f ← mk0 (← falseOp)
  let and ← sop m "_ and _" [b, b] b 20 "ac"
  let or ← sop m "_ or _" [b, b] b 30 "ac"
  discard <| sop m "_ xor _" [b, b] b 0 "ac"
  let imp ← sop m "_ implies _" [b, b] b
  let not ← sop m "not _" [b] b 10
  let x ← tVar (← newVar "B" b)
  let x1 ← tVar (← newVar "B1" b)
  let x2 ← tVar (← newVar "B2" b)
  seq m (← mk0 not #[t]) f
  seq m (← mk0 not #[f]) t
  seq m (← mk0 and #[t, x]) x
  seq m (← mk0 and #[f, x]) f
  seq m (← mk0 or #[t, x]) t
  seq m (← mk0 or #[f, x]) x
  seq m (← mk0 imp #[x1, x2]) (← mk0 or #[← mk0 not #[x1], x2])
  return m

def createQid : M ModId := do
  let m ← sysMod "QID"
  protectedImport m (← createBool)
  let s ← ssort "Id" m
  modMod m fun d => { d with qid := some #[s] }
  return m

def createQidl : M ModId := do
  let m ← sysMod "QIDL"
  importModule m (← createBool)
  importModule m (← createQid)
  discard <| sop m "_<_" [idSort, idSort] boolSort
  return m

def createTriv : M ModId := do
  let m ← sysMod "TRIV" 1
  importModule m (← createTruth)
  addSort m (.new "Elt" (.atom "TRIV"))
  return m

def createNzNat : M ModId := do
  let m ← sysMod "NZNAT"
  protectedImport m (← createBool)
  let n ← ssort "NzNat" m
  discard <| sop m "_ + _" [n, n] n 0 "ac"
  discard <| sop m "s _" [n] n
  return m

def createNat : M ModId := do
  let m ← sysMod "NAT"
  importModule m (← createBool)
  let nat ← ssort "Nat" m .initial
  let z ← ssort "Zero" m
  protectedImport m (← createNzNat)
  let b := boolSort
  let nz := (← getMod m).sorts[4]!
  addSubsort m nat nz
  addSubsort m nat z
  let or := (← getMod m).ops[6]!
  let t ← mk0 (← trueOp)
  let f ← mk0 (← falseOp)
  let zero ← sop m "0" [] z
  let succ ← sop m "s _" [nat] nz
  let pred ← sop m "p _" [nz] nat
  let gt ← sop m "_ > _" [nat, nat] b
  let lt ← sop m "_ < _" [nat, nat] b
  let le ← sop m "_ <= _" [nat, nat] b
  let ge ← sop m "_ >= _" [nat, nat] b
  discard <| sop m "_ + _" [nat, nat] nat 0 "ac"
  discard <| sop m "_ * _" [nat, nat] nat 30 "ac"
  discard <| sop m "_ div _" [nat, nat] b 30
  let eq ← sop m "eq" [nat, nat] b
  let vn ← newVar "N" nat
  let vm ← newVar "M" nat
  addVar m vn
  addVar m vm
  let sg ← getMod m
  let n ← tVar vn
  let k ← tVar vm
  let z ← mk0 zero
  let sn ← mk0 succ #[n]
  let sk ← mk0 succ #[k]
  let e (o : Op) (x y : TermId) := mkT sg o #[x, y]
  seq m (← e gt z n) f
  seq m (← e gt sn z) t
  seq m (← e gt sn sk) (← e gt n k)
  seq m (← e eq n n) t
  seq m (← e eq z sn) f
  seq m (← e eq sn z) f
  seq m (← e eq sn sk) (← e eq n k)
  seq m (← mk0 eq #[n, k]) f (← mk0 or #[← mk0 lt #[n, k], ← mk0 lt #[k, n]])
  seq m (← e lt k z) f
  seq m (← e lt z sn) t
  seq m (← e lt sn sk) (← e lt n k)
  seq m (← e le sk n) (← mk0 lt #[k, n])
  seq m (← mk0 le #[n, k]) (← mk0 or #[← mk0 eq #[n, k], ← mk0 lt #[n, k]])
  seq m (← e gt z n) f
  seq m (← e gt sn sk) (← e gt n k)
  seq m (← e gt sk z) t
  seq m (← e ge n z) t
  seq m (← e ge sn sk) (← e ge n k)
  seq m (← e ge z sn) f
  seq m (← e ge n n) t
  seq m (← mkT sg pred #[← mkT sg succ #[n]]) n
  return m

def createInt : M ModId := do
  let m ← sysMod "INT"
  protectedImport m (← createBool)
  let i ← ssort "Int" m
  let nzi ← ssort "NzInt" m
  protectedImport m (← createNat)
  let ss := (← getMod m).sorts
  let b := boolSort
  addSubsort m i ss[4]!
  addSubsort m nzi ss[6]!
  addSubsort m i nzi
  discard <| sop m "- _" [i] i 20
  let succ ← sop m "s _" [i] i
  let pred ← sop m "p _" [i] i 20
  discard <| sop m "- _" [nzi] nzi 20
  discard <| sop m "_ + _" [i, i] i 40 "ac"
  discard <| sop m "_ - _" [i, i] i 20 "a"
  discard <| sop m "_ * _" [i, i] i 30 "a"
  for n in ["_ < _", "_ <= _", "_ > _", "_ >= _"] do discard <| sop m n [i, i] b
  for n in ["_ quo _", "_ rem _", "_ divides _"] do discard <| sop m n [i, i] i
  let v ← newVar "I" i
  addVar m v
  addVar m (← newVar "J" i)
  addVar m (← newVar "K" i)
  let v ← tVar v
  -- the other equations of the original are never added: building the third fails
  let sg ← getMod m
  seq m (← mkT sg succ #[← mkT sg pred #[v]]) v
  seq m (← mkT sg pred #[← mkT sg succ #[v]]) v
  return m

def createIdentical : M ModId := do
  let m ← sysMod "IDENTICAL" 1
  protectedImport m (← createTruth)
  let u := univSort
  discard <| sop m "_ === _" [u, u] boolSort
  discard <| sop m "_ =/== _" [u, u] boolSort
  return m

def createFloat : M ModId := do
  let m ← sysMod "FLOAT"
  importModule m (← createBool)
  let f ← ssort "Float" m
  let b := boolSort
  discard <| sop m "_ + _" [f, f] f 40 "ac"
  discard <| sop m "_ - _" [f, f] f 40 "a"
  discard <| sop m "_ * _" [f, f] f 30 "a"
  discard <| sop m "_ / _" [f, f] f 30
  for n in ["_ < _", "_ <= _", "_ > _", "_ >= _"] do discard <| sop m n [f, f] b
  for n in ["exp", "log", "sqrt", "abs", "sin", "cos", "atan"] do discard <| sop m n [f] f
  discard <| sop m "pi" [] f
  discard <| sop m "- _" [f] f 20
  protectedImport m (← createInt)
  addSubsort m f (← getMod m).sorts[3]!
  return m

@[export bobj_default_module]
def defaultModuleImpl (name : String) : M (Option ModId) := do
  match name with
  | "QID" => createQid | "QIDL" => createQidl | "TRIV" => createTriv
  | "NAT" => createNat | "INT" => createInt | "FLOAT" => createFloat
  | "BOOL" => createBool | "TRUTH" => createTruth | "TRUTH-VALUE" => createTruthValue
  | "IDENTICAL" => createIdentical
  | _ => return none

/-- Build the modules that the engine refers to. -/
def initBuiltins : M Unit := do
  let index (m : ModId) : M (Std.HashMap String Nat) := do
    let ops := (← getMod m).ops
    let mut h := {}
    for i in [0:ops.size] do h := h.insert ops[i]!.key i
    return h
  let bool ← createBool
  let int ← createInt
  let float ← createFloat
  let qidl ← createQidl
  let identical ← createIdentical
  let intOps ← index int
  let floatOps ← index float
  (← read).builtin.set { bool, int, float, qidl, identical, intOps, floatOps }

end Bobj
