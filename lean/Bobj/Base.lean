import Std.Data.HashMap

/-!
# Names, sorts, operations, and the heap

The Java version of BOBJ relies on shared mutable objects: terms know their
parent, operations receive attributes after they were used in terms, modules
carry the view that describes them.  This port keeps that structure.  Mutable
objects live in arenas and are named by an index, so index equality plays the
role of Java's `==`.  Values that never change (names, sorts) are plain data
with a canonical `key` used for equality.
-/

namespace Bobj

/-! ## String helpers with Java's behaviour -/

def isSp (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t' || c == '\r'

/-- `StringTokenizer(s, delims)`: the maximal runs of characters not in `d`. -/
def tokenize (s : String) (d : Char → Bool := isSp) : Array String :=
  ((s.splitToList d).filter (· != "")).toArray

def hasSub (s pat : String) : Bool :=
  if pat.isEmpty then true else (s.splitOn pat).length > 1

/-- Text before and after the first occurrence of `pat`. -/
def cut? (s pat : String) : Option (String × String) :=
  match s.splitOn pat with
  | [] | [_] => none
  | a :: rest => some (a, pat.intercalate rest)

def trimEnd (s : String) : String :=
  if s.isEmpty then s else if isSp s.back then s.trimRight else s

/-- `Integer.parseInt`: an optional sign, then digits, within 32 bits. -/
def parseInt? (s : String) : Option Int :=
  let (neg, ds) :=
    if s.startsWith "-" then (true, s.drop 1)
    else if s.startsWith "+" then (false, s.drop 1) else (false, s)
  if ds.isEmpty || !ds.all Char.isDigit then none
  else
    let n : Int := ds.toNat!
    let v := if neg then -n else n
    if v < -2147483648 || v > 2147483647 then none else some v

/-- Java's `int` arithmetic wraps around. -/
def wrap32 (n : Int) : Int :=
  let m := (n + 2147483648) % 4294967296
  (if m < 0 then m + 4294967296 else m) - 2147483648

def sysDefault : String := "system-default"
def sysIntro : String := "system-introduced"

/-! ## Module names and sorts -/

mutual
/-- A module expression in evaluated form. -/
inductive MNode where
  | atom (s : String) (subs : List MName)
  | annot (s : String) (m : MName)
  | sum (a b : MName)
  /-- pairs of (from key, to key, from name, to name), sorts first -/
  | ren (m : MName) (map : List (String × String × String × String))
  | inst (m : MName) (args : List MArg)

/-- `view`: the view that led to this name, see `Module.instanceBy1`. -/
inductive MName where
  | mk (key : String) (node : MNode) (view : Option MArg)

/-- An argument of an instance: a view, with the names of its two modules. -/
inductive MArg where
  | mod (m : MName)
  | view (name : String) (id : Nat) (src tgt : MName)
end

namespace MName
def key : MName → String | mk k _ _ => k
def node : MName → MNode | mk _ n _ => n
def view? : MName → Option MArg | mk _ _ v => v
def withView (m : MName) (v : MArg) : MName := mk m.key m.node (some v)
instance : BEq MName := ⟨fun a b => a.key == b.key⟩
end MName

def renStr (m : List (String × String × String × String)) : String :=
  ", ".intercalate (m.map fun (_, _, a, b) => s!"sort {a} to {b}")

mutual
partial def MName.str (m : MName) : String :=
  match m.node with
  | .atom s _ => s
  | .annot s m => s!"({s}:{m.str})"
  | .sum a b => s!"{a.str} + {b.str}"
  | .ren m r => s!"({m.str}) * ({renStr r})"
  | .inst m as => s!"{m.str}[{", ".intercalate (as.map MArg.str)}]"
partial def MArg.str : MArg → String
  | .mod m => m.str
  | .view n _ _ _ => n
end

instance : ToString MName := ⟨MName.str⟩
instance : Inhabited MName := ⟨.mk "" (.atom "" []) none⟩

namespace MName
def atom (s : String) (subs : List MName := []) : MName := mk s (.atom s subs) none
def annot' (s : String) (m : MName) : MName := mk s!"({s}:{m.key})" (.annot s m) none
def sum (a b : MName) : MName := mk s!"<{a.key}+{b.key}>" (.sum a b) none
def inst (m : MName) (as : List MArg) : MName :=
  mk s!"{m.key}[{",".intercalate (as.map MArg.str)}]" (.inst m as) none
def ren (m : MName) (r : List (String × String × String × String)) : MName :=
  let ks := (r.map fun (a, b, _, _) => a ++ "=>" ++ b).toArray.qsort (· < ·)
  mk s!"{m.key}*({";".intercalate ks.toList})" (.ren m r) none

def isAtom (m : MName) : Bool := m.node matches .atom ..
/-- `hasNotation()` -/
def isAnnot (m : MName) : Bool := m.node matches .annot ..
/-- The Java field `atom`, null except for atoms and annotations. -/
def atomStr? (m : MName) : Option String :=
  match m.node with | .atom s _ | .annot s _ => some s | _ => none
def isAtomOf (m : MName) (s : String) : Bool := m.atomStr? == some s
/-- The Java field `subexps`, as far as it holds module names. -/
def subs (m : MName) : List MName :=
  match m.node with
  | .atom _ l => l | .annot _ m => [m] | .sum a b => [a, b]
  | .ren m _ => [m] | .inst m _ => [m]

/-- `addAnnotation` -/
def annotate (m : MName) (s : String) : MName :=
  match m.node with
  | .inst b _ => if b.isAnnot && b.isAtomOf s then m else annot' s m
  | _ => annot' s m

partial def hasNotation (m : MName) (s : String) : Bool :=
  match m.node with
  | .annot a _ => a == s
  | .inst b as => b.isAtomOf s || as.any fun
      | .mod x => x.hasNotation s
      | .view n _ _ t => n == t.str
  | _ => false

def chAbs (m old new : MName) : MName := if m == old then new else m

partial def ch (m old new : MName) : MName :=
  if m == old then new else
  match m.node with
  | .atom .. => m
  | .annot s b => (b.ch old new).annotate s
  | .sum a b => sum (a.ch old new) (b.ch old new)
  | .ren b r => ren (b.ch old new) r
  | .inst b as => inst (b.ch old new) (as.map fun
      | .mod x => .mod (x.ch old new)
      | .view n i s t =>
        if t.str == n then
          match new.view? with
          | some v@(.view _ _ vs _) =>
            if vs == t then v else .view (t.ch old new).str i s t
          | _ => .view (t.ch old new).str i s t
        else .view n i s t)

partial def chParam (m : MName) (old new : String) : MName :=
  match m.node with
  | .atom .. => m
  | .annot s b => if s == old then b.annotate new else (b.chParam old new).annotate s
  | .sum a b => sum (a.chParam old new) (b.chParam old new)
  | .ren b r => ren (b.chParam old new) r
  | .inst b as => inst (b.chParam old new) (as.map fun
      | .mod x => .mod (x.chParam old new)
      | v => v)

partial def containsToken (m : MName) (s : String) : Bool :=
  match m.node with
  | .atom a _ => a == s
  | .annot a _ => a == s
  | .sum a b => a.containsToken s || b.containsToken s
  | .inst b _ => b.containsToken s
  | .ren .. => false
end MName

inductive SKind | plain | initial | hidden
  deriving BEq, Inhabited

structure Srt where
  name : String
  mod : MName
  kind : SKind := .plain
  info : String := "no information available."
  key : String
  deriving Inhabited

namespace Srt
instance : BEq Srt := ⟨fun a b => a.key == b.key⟩
def new (name : String) (mod : MName) (kind : SKind := .plain)
    (info : String := "no information available.") : Srt :=
  { name, mod, kind, info, key := name ++ "." ++ mod.key }
def sys (s : Srt) : Bool := s.info == sysDefault
def isHidden (s : Srt) : Bool := s.kind == .hidden
def isInitial (s : Srt) : Bool := s.kind == .initial
/-- Types of the modules whose names must not be annotated. -/
abbrev Env := Array (MName × Nat)

def Env.initial (e : Env) (m : MName) : Bool :=
  match e.find? (·.1 == m) with
  | some (_, t) => t == 0
  | none => false

def keepKind (s : Srt) : SKind := s.kind

def annotate (s : Srt) (n : String) (env : Env) : Srt :=
  if s.sys || env.initial s.mod || s.mod.isAnnot || s.isInitial then s
  else new s.name (s.mod.annotate n) .plain s.info
def ch (s : Srt) (a b : MName) : Srt := new s.name (s.mod.ch a b) s.keepKind s.info
def chAbs (s : Srt) (a b : MName) : Srt := new s.name (s.mod.chAbs a b) s.keepKind s.info
def chParam (s : Srt) (a b : String) : Srt := new s.name (s.mod.chParam a b) s.keepKind s.info
end Srt

abbrev Env := Srt.Env

/-! ## The subsort relation, kept transitively closed -/

structure SubS where
  /-- each sort with the sorts below it -/
  ents : Array (Srt × Array Srt) := #[]
  deriving Inhabited

namespace SubS
def kids? (r : SubS) (p : Srt) : Option (Array Srt) := (r.ents.find? (·.1 == p)).map (·.2)

def put (r : SubS) (p : Srt) (v : Array Srt) : SubS :=
  match r.ents.findIdx? (·.1 == p) with
  | some i => { ents := r.ents.modify i fun (k, _) => (k, v) }
  | none => { ents := r.ents.push (p, v) }

def ins (v : Array Srt) (s : Srt) : Array Srt := if v.contains s then v else v.push s

/-- `none`: the pair contradicts the relation. -/
def add (r : SubS) (parent child : Srt) : Option SubS := Id.run do
  let pv := (r.kids? parent).getD #[]
  let cv := if parent == child then #[] else (r.kids? child).getD #[]
  if cv.contains parent then return none
  let pv := cv.foldl ins (ins pv child)
  let r := (r.put parent pv).put child cv
  return some { ents := r.ents.map fun (k, v) =>
    if v.contains parent then (k, cv.foldl ins (ins v child)) else (k, v) }

def isSub (r : SubS) (parent child : Srt) : Bool :=
  (parent.name == "Universal" && parent.sys) ||
  match r.kids? parent with
  | some v => v.contains child
  | none => false

/-- A sort below `s2` that also fits `s1`. -/
def canApply (r : SubS) (s1 s2 : Srt) : Option Srt :=
  match r.kids? s2 with
  | some v => v.find? fun t => r.isSub s1 t
  | none => none

def map (r : SubS) (f : Srt → Srt) : SubS :=
  r.ents.foldl (fun acc (k, v) => acc.put (f k) (v.map f)) {}

/-- Like `map`, but rebuilt pair by pair, ignoring contradictions. -/
def mapAdd (r : SubS) (f : Srt → Srt) : SubS :=
  r.ents.foldl (fun acc (k, v) =>
    v.foldl (fun acc c => (acc.add (f k) (f c)).getD acc) acc) {}
end SubS

/-! ## Variables, operations, equations -/

structure Var where
  uid : Nat
  name : String
  sort : Srt
  deriving Inhabited
instance : BEq Var := ⟨fun a b => a.name == b.name && a.sort == b.sort⟩

inductive Tok | str (s : String) | sort (s : Srt)
  deriving Inhabited

/-- The part of an operation that never changes; `uid` finds the rest. -/
structure Op where
  uid : Nat
  name : String
  /-- text between the argument positions, trimmed -/
  pieces : Array String
  mod? : Option MName
  args : Array Srt
  res : Srt
  prod : Array Tok
  key : String
  deriving Inhabited

namespace Op
instance : BEq Op := ⟨fun a b => a.key == b.key⟩
def mod (o : Op) : MName := o.mod?.getD default
def arity (o : Op) : Nat := o.args.size
def isConst (o : Op) : Bool := o.args.isEmpty
def isMix (o : Op) : Bool := o.pieces.size > 1
def startsHole (o : Op) : Bool := o.name.startsWith "_"
def endsHole (o : Op) : Bool := o.name.endsWith "_"
def cleanName (o : Op) : String :=
  let r := if o.startsHole then (o.name.drop 1).trim else o.name
  let r := if r.endsWith "_" then (r.dropRight 1).trim else r
  if r.contains '_' then o.name else r
end Op

structure OpAttr where
  assoc : Bool := false
  comm : Bool := false
  idem : Bool := false
  id : Option Op := none
  implicitId : Option Op := none
  prio : Int := 0
  behavioral : Bool := true
  gather : Option (Array String) := none
  strategy : Option (Array Int) := none
  info : String := ""
  deriving Inhabited

def OpAttr.identity (a : OpAttr) : Option Op := a.id <|> a.implicitId

abbrev TermId := Nat
abbrev ModId := Nat
abbrev ViewId := Nat

structure Equation where
  uid : Nat := 0
  left : TermId
  right : TermId
  cond : Option TermId := none
  info : String := ""
  name : Option String := none
  /-- the module and the line where it was written, for the browser version -/
  home : String := ""
  line : Nat := 0
  deriving Inhabited

inductive Head | var (v : Var) | op (o : Op)
  deriving Inhabited

structure TermData where
  head : Head
  /-- index of the (possibly shared) array of subterms -/
  subs : Nat
  retract : Array (Option Srt)
  sort : Srt
  parent : Option TermId := none
  nocheck : Bool := false
  nogcheck : Bool := false
  noscheck : Bool := false
  hasRetract : Bool := false
  /-- the term was written between parentheses -/
  paren : Bool := false
  cond : Option TermId := none
  usedeq : Option (Array String) := none
  coindAssume : Bool := false
  changed : Bool := false
  deriving Inhabited

structure ModData where
  /-- 0: `obj` (initial), 1: `th` (loose), 2: `bth`/`dth` (behavioral) -/
  ty : Nat
  name : MName
  sorts : Array Srt := #[]
  vars : Array Var := #[]
  subs : SubS := {}
  ops : Array Op := #[]
  /-- longest first -/
  tokens : Array String := #["="]
  /-- operation key to pool of overloaded operations -/
  compat : Std.HashMap String Nat := {}
  firsts : Array String := #["("]
  lasts : Array String := #[")"]
  balanced : Bool := true
  explicitRetract : Bool := true
  /-- sorts of quoted identifiers -/
  qid : Option (Array Srt) := none
  params : Nat := 0
  paraMods : Array ModId := #[]
  paraNames : Array String := #[]
  protects : Array MName := #[]
  extends_ : Array MName := #[]
  uses : Array MName := #[]
  bindings : Option (Array (MName × ModId)) := none
  levels : Option (Array Nat) := none
  mask : Array Equation := #[]
  eqs : Array Equation := #[]
  /-- equations that are not used for rewriting -/
  geqs : Array Equation := #[]
  view : Option ViewId := none
  props : Array (String × String) := #[]
  deriving Inhabited

structure ViewData where
  morphism : Bool := false
  name : String
  main : Option ModId := none
  source : ModId
  target : ModId
  smodule : ModId
  tmodule : ModId
  sortMap : Array (Srt × Srt) := #[]
  opMap : Array (Op × Op) := #[]
  varMap : Array (Var × Var) := #[]
  trans : Array (TermId × TermId) := #[]
  allowSortDef : Bool := true
  views : Array ViewId := #[]
  /-- the map as given by the user, for printing -/
  recSorts : Array (Srt × Srt) := #[]
  recOps : Array (Op × Op) := #[]
  recTerms : Array (TermId × TermId) := #[]
  deriving Inhabited

/-! ## The monad -/

inductive ErrKind | term | sig | view | parse | mod | overflow | quit
  deriving BEq, Inhabited

structure Err where
  kind : ErrKind
  msg : String
  /-- number of readings, for ambiguous terms -/
  count : Nat := 0
  deriving Inhabited

/-- Modules that Java creates once, as static fields. -/
structure Builtin where
  bool : ModId := 0
  int : ModId := 0
  float : ModId := 0
  qidl : ModId := 0
  identical : ModId := 0
  /-- positions of the operations in `INT` and `FLOAT` -/
  intOps : Std.HashMap String Nat := {}
  floatOps : Std.HashMap String Nat := {}
  deriving Inhabited

structure Statics where
  trace : Bool := false
  turnoff2Eq : Bool := false
  turnoff3Eq : Bool := false
  showRetract : Bool := true
  depth : Nat := 0
  /-- a rewrite was undone to end a loop -/
  nonterm : Bool := false
  /-- how deep reductions may be nested -/
  maxDepth : Nat := 4000
  /-- how many rewrites one command may do; 0 for no limit -/
  fuel : Nat := 0
  rewrites : Nat := 0
  deriving Inhabited

/-! ### What the browser version records

Nothing is recorded, and the results are the same, unless `on` is set. -/

/-- One rewrite. What was done on the way to its result follows it, one
level deeper. -/
structure RecNode where
  depth : Nat
  /-- `eq`: an equation; `compare`: `==` and `=/=`; `builtin`; `seen`: a result
  from earlier in the same command -/
  kind : String
  term : String
  eqn : Option Equation := none
  eqnText : String := ""
  binds : Array (String × String) := #[]
  /-- the right side with the bindings -/
  right : String := ""
  result : String := ""
  /-- the expression around it afterwards -/
  whole : String := ""
  deriving Inhabited

/-- One instantiation of a parameterized module. -/
structure RecInst where
  depth : Nat
  generic : ModId
  result : ModId
  names : Array String
  args : Array ModId
  /-- the modules that it imports: how the name was written, the view from the
  general to the special one, the result -/
  parts : Array (MName × ViewId × ModId)
  deriving Inhabited

structure Recorder where
  on : Bool := false
  depth : Nat := 0
  limit : Nat := 400
  full : Bool := false
  nodes : Array RecNode := #[]
  /-- the rewrite that was finished last -/
  closed : Option Nat := none
  instDepth : Nat := 0
  quiet : Nat := 0
  insts : Array RecInst := #[]
  /-- how much of a view was written down: sorts, operations, terms -/
  given : Array (ViewId × Nat × Nat × Nat) := #[]
  /-- the trace of `cred` -/
  log : String := ""
  deriving Inhabited

structure Ctx where
  uid : IO.Ref Nat
  attrs : IO.Ref (Array OpAttr)
  terms : IO.Ref (Array TermData)
  subs : IO.Ref (Array (Array TermId))
  mods : IO.Ref (Array ModData)
  views : IO.Ref (Array ViewData)
  pools : IO.Ref (Array (Array Op))
  st : IO.Ref Statics
  builtin : IO.Ref Builtin
  /-- the modules that have been defined -/
  pool : IO.Ref (Array (MName × ModId))
  out : IO.Ref String
  /-- results of the last reductions, by module, sort and text -/
  cache : IO.Ref (Std.HashMap String TermId)
  cacheSize : IO.Ref Nat
  /-- the last rewrite steps as texts, to notice `a → b → a` -/
  steps : IO.Ref (Array (String × String))
  recd : IO.Ref Recorder

abbrev M := ReaderT Ctx (EIO Err)

def fail (k : ErrKind) (msg : String) : M α := throw { kind := k, msg }

def io (x : IO α) : M α := fun _ => x.toEIO fun e => { kind := .quit, msg := toString e }

def Ctx.new : IO Ctx := do
  return { uid := ← IO.mkRef 0, attrs := ← IO.mkRef #[], terms := ← IO.mkRef #[]
           subs := ← IO.mkRef #[#[]], mods := ← IO.mkRef #[], views := ← IO.mkRef #[]
           pools := ← IO.mkRef #[], st := ← IO.mkRef {}, builtin := ← IO.mkRef {}
           pool := ← IO.mkRef #[]
           out := ← IO.mkRef "", cache := ← IO.mkRef {}, cacheSize := ← IO.mkRef 0
           steps := ← IO.mkRef #[], recd := ← IO.mkRef {} }

@[inline] def modSt (f : Statics → Statics) : M Unit := do (← read).st.modify f
@[inline] def getSt : M Statics := do (← read).st.get
@[inline] def modRec (f : Recorder → Recorder) : M Unit := do (← read).recd.modify f
@[noinline] def recording : M Bool := return (← (← read).recd.get).on
def getBI : M Builtin := do (← read).builtin.get

/-- `orElse` that ignores every error, as Java's `catch (Exception e) {}`. -/
@[inline] def tryOpt (x : M α) : M (Option α) := do
  try return some (← x)
  catch e => if e.kind == .quit || e.kind == .overflow then throw e else return none

/- The arrays of the state are changed in place only while nothing else refers
to them. The functions that read them are not inlined, so that the compiler
cannot delay a read, and keep the old array, until after a change. -/

@[noinline] def refSize (r : IO.Ref (Array α)) : M Nat := return (← r.get).size

/-- Append to an array and return the index. -/
def pushRef (r : IO.Ref (Array α)) (x : α) : M Nat := do
  let n ← refSize r
  r.modify (·.push x)
  return n

def newUid : M Nat := do (← read).uid.modifyGet fun n => (n, n + 1)

def newVar (name : String) (sort : Srt) : M Var :=
  return { uid := ← newUid, name := name.trim, sort }
def Var.reSort (v : Var) (s : Srt) : M Var := return { uid := ← newUid, name := v.name, sort := s }

@[noinline] def getAttr (o : Op) : M OpAttr := do return (← (← read).attrs.get)[o.uid]!
@[inline] def modAttr (o : Op) (f : OpAttr → OpAttr) : M Unit := do
  (← read).attrs.modify fun a => a.modify o.uid f

@[noinline] def getMod (m : ModId) : M ModData := do return (← (← read).mods.get)[m]!
@[inline] def modMod (m : ModId) (f : ModData → ModData) : M Unit := do
  (← read).mods.modify fun a => a.modify m f
def allocMod (d : ModData) : M ModId := do
  pushRef (← read).mods (d)
def cloneMod (m : ModId) : M ModId := do allocMod { ← getMod m with mask := #[] }

@[noinline] def getView (v : ViewId) : M ViewData := do return (← (← read).views.get)[v]!
@[inline] def modView (v : ViewId) (f : ViewData → ViewData) : M Unit := do
  (← read).views.modify fun a => a.modify v f
def allocView (d : ViewData) : M ViewId := do
  pushRef (← read).views (d)

@[noinline] def getT (t : TermId) : M TermData := do return (← (← read).terms.get)[t]!
@[inline] def modT (t : TermId) (f : TermData → TermData) : M Unit := do
  (← read).terms.modify fun a => a.modify t f
def allocT (d : TermData) : M TermId := do
  pushRef (← read).terms (d)
@[noinline] def subsOf (d : TermData) : M (Array TermId) := do
  return (← (← read).subs.get)[d.subs]!
@[inline] def kids (t : TermId) : M (Array TermId) := do subsOf (← getT t)
def setKid (t : TermId) (i : Nat) (k : TermId) : M Unit := do
  let d ← getT t
  (← read).subs.modify fun a => a.modify d.subs fun s => s.set! i k

/-- Output is collected and flushed after each command. -/
def put (s : String) : M Unit := do (← read).out.modify (· ++ s)
def putLn (s : String) : M Unit := do put s; put "\n"
def flush : M Unit := do
  let s ← (← read).out.modifyGet fun s => (s, "")
  io do let h ← IO.getStdout; h.putStr s; h.flush

/-- Break a text into lines of about 70 characters. -/
def format (txt : String) (pre : Nat := 0) : String := Id.run do
  let mut r := ""
  let mut size := pre
  for t in tokenize txt (fun c => c == ' ' || c == '\n') do
    if size + t.length < 70 then
      r := r ++ t ++ " "
      size := size + t.length + 1
    else
      r := r ++ "\n    " ++ t ++ " "
      size := 5 + t.length
  return r

/-! ## Operations -/

/-- One blank around argument positions, as in `_ + _`. -/
def normalizeOp (name : String) : String := Id.run do
  let parts := (name.splitOn "_").toArray
  let mut r := ""
  for i in [0:parts.size] do
    let p := parts[i]!.trim
    if r.endsWith "_" then r := r ++ " " ++ p
    else r := r ++ p
    if i + 1 < parts.size then
      r := if !r.endsWith "_" && !r.endsWith " " then r ++ " _" else r ++ "_"
  return r.trim

def opKey (name : String) (args : Array Srt) (res : Srt) (m : Option MName) : String :=
  let a := args.foldl (fun s x => s ++ " " ++ x.key) (name ++ ":")
  a ++ "->" ++ res.key ++ (match m with | some m => "@" ++ m.key | none => "")

def newOp (name : String) (args : Array Srt) (res : Srt) (m : Option MName) : M Op := do
  if name.trim.isEmpty then fail .sig "Empty string can't be operation name"
  let holes := name.splitOn "_" |>.length
  if holes > 1 && holes - 1 != args.size then
    fail .sig s!"Expect {holes - 1} argument(s) for operation {name}"
  let t := name.trim
  let prio : Int :=
    if holes == 1 then 0
    else if !t.startsWith "_" && !t.endsWith "_" then 0
    else if !t.startsWith "_" && t.endsWith "_" && args.size == 1 then 15
    else 41
  let mut prod : Array Tok := #[]
  if args.isEmpty then prod := (tokenize name (· == ' ')).map .str
  else if holes > 1 then
    let mut i := 0
    for p in name.splitOn "_" do
      for w in tokenize p (· == ' ') do prod := prod.push (.str w)
      if h : i < args.size then prod := prod.push (.sort args[i])
      i := i + 1
  else
    prod := prod.push (.str name) |>.push (.str "(")
    for i in [0:args.size] do
      prod := prod.push (.sort args[i]!)
      if i + 1 < args.size then prod := prod.push (.str ",")
    prod := prod.push (.str ")")
  let nm := normalizeOp name.trim
  let uid ← pushRef (← read).attrs ({ prio })
  return { uid, name := nm, pieces := ((nm.splitOn "_").map String.trim).toArray
           mod? := m, args, res, prod, key := opKey nm args res m }

/-- A new operation with the attributes of another one. -/
def deriveOp (o : Op) (name : String) (args : Array Srt) (res : Srt) (m : Option MName)
    (f : OpAttr → OpAttr := id) : M Op := do
  let n ← newOp name args res m
  let a ← getAttr o
  modAttr n fun _ => f a
  return n

def Op.copy (o : Op) : M Op := do
  let a ← getAttr o
  let uid ← pushRef (← read).attrs (a)
  return { o with uid }

mutual
partial def Op.mapNames (o : Op) (fs : Srt → Srt) (fm : MName → MName) : M Op := do
  let n ← deriveOp o o.name (o.args.map fs) (fs o.res) (o.mod?.map fm)
  let a ← getAttr o
  let i ← mapOptOp a.id fs fm
  let j ← mapOptOp a.implicitId fs fm
  modAttr n fun x => { x with id := i, implicitId := j }
  return n
partial def mapOptOp (o : Option Op) (fs : Srt → Srt) (fm : MName → MName) : M (Option Op) :=
  match o with
  | some o => return some (← o.mapNames fs fm)
  | none => return none
end

def Op.ch (o : Op) (a b : MName) : M Op := o.mapNames (·.ch a b) (·.ch a b)
def Op.chAbs (o : Op) (a b : MName) : M Op := o.mapNames (·.chAbs a b) (·.chAbs a b)
def Op.chParam (o : Op) (a b : String) : M Op := o.mapNames (·.chParam a b) (·.chParam a b)
def Op.chSort (o : Op) (a b : Srt) : M Op := o.mapNames (fun s => if s == a then b else s) id

def Op.annotate (o : Op) (n : String) (env : Env) : M Op := do
  if (← getAttr o).info == sysDefault || env.initial o.mod || o.mod.isAnnot then return o
  deriveOp o o.name (o.args.map (·.annotate n env)) (o.res.annotate n env)
    (some (o.mod.annotate n)) fun a => { a with implicitId := none }

/-- Rename when the words of the name match those of `from`. -/
partial def Op.rename (o : Op) (frm to : String) : M Op := do
  let ws (s : String) := tokenize s fun c => c == '_' || c == ' '
  if ws frm != ws o.name then return o
  let n ← newOp to o.args o.res o.mod?
  let a ← getAttr o
  let i ← a.id.mapM fun i => i.rename frm to
  -- the priority is the default of the new name, and `info` is dropped
  modAttr n fun x => { a with prio := x.prio, info := x.info, id := i }
  return n

def Op.balanced (o : Op) : Bool := Id.run do
  let mut st : List String := []
  for t in o.prod do
    if let .str s := t then
      if s == "(" || s == "{" || s == "[" then st := s :: st
      else if s == ")" || s == "}" || s == "]" then
        match st with
        | [] => return false
        | a :: r =>
          if a ++ s == "()" || a ++ s == "[]" || a ++ s == "{}" then st := r else return false
  return st.isEmpty

def setGather (o : Op) (g : Array String) : M Unit := do
  if g.size != o.args.size then fail .sig s!"expect {o.args.size} in gather definition"
  modAttr o fun a => { a with gather := some g }

def Op.isAttribute (o : Op) : M Bool := return !o.res.isHidden && (← getAttr o).behavioral
def Op.isMethod (o : Op) : M Bool := return o.res.isHidden && (← getAttr o).behavioral
def Op.isSys (o : Op) : M Bool := return (← getAttr o).info == sysDefault

/-! ## Fixed names -/

def mTV : MName := .atom "TRUTH-VALUE"
def mTruth : MName := .atom "TRUTH"
def mBool : MName := .atom "BOOL"
def mBOBJ : MName := .atom "BOBJ"
def boolSort : Srt := .new "Bool" mTV .plain sysDefault
def univSort : Srt := .new "Universal" mTruth .plain sysDefault
def idSort : Srt := .new "Id" (.atom "QID") .plain sysDefault
def keyTrue : String := opKey "true" #[] boolSort (some mTV)
def keyFalse : String := opKey "false" #[] boolSort (some mTV)
def keyMetaEq : String := opKey "_ == _" #[univSort, univSort] boolSort (some mTruth)
def keyMetaNeq : String := opKey "_ =/= _" #[univSort, univSort] boolSort (some mTruth)
def keyMetaIf : String := opKey "if _ then _ else _ fi" #[boolSort, univSort, univSort] univSort (some mTruth)
def keyAnd : String := opKey "_ and _" #[boolSort, boolSort] boolSort (some mBool)
def keyOr : String := opKey "_ or _" #[boolSort, boolSort] boolSort (some mBool)
def keyNot : String := opKey "not _" #[boolSort] boolSort (some mBool)
def keyIdEq : String := opKey "_ === _" #[univSort, univSort] boolSort (some (.atom "IDENTICAL"))
def keyIdNeq : String := opKey "_ =/== _" #[univSort, univSort] boolSort (some (.atom "IDENTICAL"))
def keySetsort : String := opKey "~setsort~" #[univSort, univSort] univSort (some mBOBJ)
def keySort : String := opKey "~sort~" #[univSort] idSort (some mBOBJ)
def keyFinalSort : String := opKey "~sort*~" #[univSort] idSort (some mBOBJ)

def newSysOp (name : String) (args : Array Srt) (res : Srt) (m : MName)
    (f : OpAttr → OpAttr := id) : M Op := do
  let o ← newOp name args res (some m)
  modAttr o fun a => f { a with info := sysDefault }
  return o

def setsortOp : M Op := newSysOp "~setsort~" #[univSort, univSort] univSort mBOBJ
def sortOp : M Op := newSysOp "~sort~" #[univSort] idSort mBOBJ
def finalSortOp : M Op := newSysOp "~sort*~" #[univSort] idSort mBOBJ
def trueOp : M Op := newSysOp "true" #[] boolSort mTV
def falseOp : M Op := newSysOp "false" #[] boolSort mTV

end Bobj
