/-
  Entry points for the browser version: the page hands over a document and
  asks for the result of one module, view or command at a time.

  The state after every item is kept, so that after an edit only the items
  from the first changed character onward are carried out again.
-/
import Bobj.Commands
import Bobj.J

namespace Bobj.Web

/-- The contents of all references of the interpreter, between two items. -/
structure State where
  uid : Nat
  attrs : Array OpAttr
  terms : Array TermData
  subs : Array (Array TermId)
  mods : Array ModData
  views : Array ViewData
  pools : Array (Array Op)
  st : Statics
  builtin : Builtin
  pool : Array (MName × ModId)
  cache : Std.HashMap String TermId
  cacheSize : Nat
  steps : Array (String × String)
  se : Session
  /-- where reading goes on: position, line, column -/
  pos : Nat := 0
  line : Nat := 1
  col : Nat := 0
  deriving Inhabited

structure Snap where
  /-- how far the text was looked at -/
  seen : Nat
  state : State
  json : String
  deriving Inhabited

/- References that a global one refers to are treated as shared between
threads, and arrays in them are copied with every change. So the global state
has no context, but only its contents. -/
structure S where
  base : Option State := none
  text : Array Char := #[]
  /-- results of later terms are never referred to in this document -/
  forget : Bool := false
  snaps : Array Snap := #[]
  next : Nat := 0
  done : Bool := false

instance : Inhabited S := ⟨{}⟩
initialize webRef : IO.Ref S ← IO.mkRef {}
initialize printed : IO.Ref String ← IO.mkRef ""

def save (c : Ctx) (se : IO.Ref Session) (pos line col : Nat) : IO State := do
  return { uid := ← c.uid.get, attrs := ← c.attrs.get, terms := ← c.terms.get, subs := ← c.subs.get
           mods := ← c.mods.get, views := ← c.views.get, pools := ← c.pools.get, st := ← c.st.get
           builtin := ← c.builtin.get, pool := ← c.pool.get, cache := ← c.cache.get
           cacheSize := ← c.cacheSize.get, steps := ← c.steps.get, se := ← se.get, pos, line, col }

/-- A new context with these contents. -/
def restore (s : State) : IO (Ctx × IO.Ref Session) := do
  let c ← Ctx.new
  let se ← IO.mkRef s.se
  c.uid.set s.uid; c.attrs.set s.attrs; c.terms.set s.terms; c.subs.set s.subs
  c.mods.set s.mods; c.views.set s.views; c.pools.set s.pools; c.st.set s.st
  c.builtin.set s.builtin; c.pool.set s.pool; c.cache.set s.cache
  c.cacheSize.set s.cacheSize; c.steps.set s.steps
  return (c, se)

def stream : IO.FS.Stream where
  flush := pure ()
  read _ := return .empty
  getLine := return ""
  isTty := return false
  write _ := pure ()
  putStr s := printed.modify (· ++ s)

/-- Run in the interpreter; an error gives its message. -/
def runM (c : Ctx) (x : M α) : IO (Except Err α) := (x.run c).toBaseIO >>= fun
  | .ok a => return .ok a
  | .error e => return .error e

/-- Start; browsers give little stack, so reductions may nest `depth` deep. -/
@[export bobj_web_init]
def init (depth fuel : UInt32) : IO Unit := do
  let _ ← IO.setStdout stream
  let c ← Ctx.new
  let se ← IO.mkRef ({ files := false } : Session)
  match ← runM c initBuiltins with
  | .ok _ => pure ()
  | .error e => throw (.userError e.msg)
  c.st.modify fun s => { s with maxDepth := depth.toNat, fuel := fuel.toNat }
  webRef.set { base := some (← save c se 0 1 0) }

def srcAt (text : Array Char) (s : State) : IO Src := do
  let r ← Src.new "" true
  let buf ← IO.mkRef text
  let pos ← IO.mkRef s.pos
  let line ← IO.mkRef s.line
  let col ← IO.mkRef s.col
  return { r with buf, pos, line, col }

/-- Load a document; returns how many leading items are still valid. -/
@[export bobj_web_source]
def setSource (src : String) : IO UInt32 := do
  let s ← webRef.get
  let src := if src.endsWith "\n" then src else src ++ "\n"
  let text := src.toList.toArray
  let forget := !(hasSub src "call-that" || hasSub src "apply")
  let mut same := 0
  while same < text.size && same < s.text.size && text[same]! == s.text[same]! do same := same + 1
  let whole := text.size == s.text.size && same == text.size
  let keep := if forget != s.forget then #[] else s.snaps.takeWhile fun k => whole || k.seen < same
  webRef.set { s with text, forget, snaps := keep, next := 0, done := false }
  return keep.size.toUInt32

/-! ## What the page shows -/

def strs (l : List String) : J := .a (l.map .s)
def clip (s : String) (n : Nat := 3000) : String := if s.length > n then s.take n ++ " ..." else s

/-- `B` and what it stands for, in `pr B is G[...]`. -/
def splitAlias (n : MName) : String × MName :=
  match n.node with
  | .atom a (x :: _) => (a, x)
  | _ => ("", n)

def attrStr (o : Op) : M String := do
  let a ← getAttr o
  let mut l := #[]
  if a.assoc then l := l.push "assoc"
  if a.comm then l := l.push "comm"
  if a.idem then l := l.push "idem"
  if let some i := a.id then l := l.push s!"id: {i.name}"
  if let some g := a.strategy then l := l.push s!"strat ({" ".intercalate (g.toList.map toString)})"
  if !a.behavioral then l := l.push "ncong"
  return " ".intercalate l.toList

def eqJ (e : Equation) : M J := do
  return .o [("t", .s (clip (← eqnStr e))), ("h", .s e.home), ("l", .n e.line)]

def moduleJ (m : ModId) : M J := do
  let s ← getMod m
  let builtin ← isBuiltIn m
  let sorts := s.sorts.filter fun x => builtin || !x.sys
  let ops ← s.ops.filterM fun o => return builtin || !(← o.isSys)
  let eqs := (s.eqs ++ s.geqs).filter fun e => builtin || !(e.info == sysDefault || e.info == sysIntro)
  let name (x : MName) : J :=
    let (a, b) := splitAlias x
    .o [("a", .s a), ("n", .s b.str)]
  let mut params := #[]
  let lv := s.levels.getD #[]
  for i in [0:s.paraNames.size] do
    let group := (lv.takeWhile (· ≤ i)).size
    params := params.push (J.o [("n", .s s.paraNames[i]!), ("t", .s (← modName s.paraMods[i]!).str), ("g", .n group)])
  let opJ (o : Op) : M J := return .o [("n", .s o.name), ("d", strs (o.args.toList.map s.sortStr)),
    ("r", .s (s.sortStr o.res)), ("a", .s (← attrStr o)), ("m", .s o.mod.str)]
  let imports := (s.protects.toList.map (("protecting", ·))) ++ s.extends_.toList.map (("extending", ·))
    ++ s.uses.toList.map (("using", ·))
  return .o [("name", .s s.name.str), ("ty", .n s.ty), ("params", .a params.toList),
    ("imports", .a (imports.map fun (k, x) => .a [.s k, name x])),
    ("sorts", .a (sorts.toList.map fun x => .o [("n", .s (s.sortStr x)), ("m", .s x.mod.str), ("h", .b x.isHidden)])),
    ("subsorts", strs s.subsortStr),
    ("ops", .a (← (ops.extract 0 150).toList.mapM opJ)),
    ("eqs", .a (← (eqs.extract 0 150).toList.mapM eqJ)), ("neqs", .n eqs.size)]

/-- What a view sends elsewhere: triples of kind, from, to. Whatever keeps its
name is left out, unless `all`. -/
def mapsJ (v : ViewId) (all : Bool) (given : Option (Nat × Nat × Nat) := none) : M (List J) := do
  let d ← getView v
  let mut r := #[]
  let row (k a b : String) (g : Bool) := J.a [.s k, .s a, .s (clip b 600), .b g]
  let (gs, go, gt) := given.getD (0, 0, 0)
  for i in [0:d.sortMap.size] do
    let (a, b) := d.sortMap[i]!
    if !a.sys && (all || a.name != b.name) then r := r.push (row "sort" a.name b.name (i < gs))
  for i in [0:d.opMap.size] do
    let (a, b) := d.opMap[i]!
    if !(← a.isSys) && (all || a.name != b.name) then r := r.push (row "op" a.name b.name (i < go))
  for i in [0:d.trans.size] do
    let (a, b) := d.trans[i]!
    let a ← strT a
    let b ← strT b
    if all || a != b then r := r.push (row "op" a b (i < gt))
  return r.toList

def viewJ (v : ViewId) (given : Array (ViewId × Nat × Nat × Nat)) : M J := do
  let d ← getView v
  let params ← match d.main with
    | some p => do
      let p ← getMod p
      (List.range p.paraNames.size).mapM fun i => return s!"{p.paraNames[i]!} :: {← modName p.paraMods[i]!}"
    | none => pure []
  return .o [("name", .s d.name), ("from", .s (← modName d.source).str), ("to", .s (← modName d.target).str),
    ("params", strs params), ("maps", .a (← mapsJ v true (given.find? (·.1 == v) |>.map (·.2))))]

/-- A name such as `G[view to TERM[N] is op x to 0 . end]`: the module that is
instantiated, and what the views in the brackets change. -/
partial def specJ (n : MName) : M J := do
  match n.node with
  | .inst main args =>
    let args ← args.mapM fun
      | .view name i src tgt => return .o [("name", .s name), ("from", .s src.str), ("to", .s tgt.str), ("maps", .a (← mapsJ i false))]
      | .mod m => return .o [("name", .s m.str), ("from", .s ""), ("to", .s m.str), ("maps", .a [])]
    return .o [("main", .s (match main.node with | .annot a _ => a | _ => main.str)), ("args", .a args)]
  | _ => return .o [("main", .s n.str), ("args", .a [])]

def instJ (i : RecInst) : M J := do
  let g ← getMod i.generic
  let r ← getMod i.result
  let mut args := #[]
  for k in [0:i.args.size] do
    let a ← getMod i.args[k]!
    let maps ← match a.view with | some v => mapsJ v true | none => pure []
    let vn ← match a.view with | some v => (·.name) <$> getView v | none => pure ""
    args := args.push (J.o [("p", .s (g.paraNames[k]?.getD "")),
      ("t", .s (← match g.paraMods[k]? with | some p => (·.str) <$> modName p | none => pure "")),
      ("m", .s a.name.str), ("v", .s vn), ("maps", .a maps)])
  let mut rest := []
  for k in [0:r.paraNames.size] do
    rest := rest ++ [s!"{r.paraNames[k]!} :: {← modName r.paraMods[k]!}"]
  let parts ← i.parts.toList.mapM fun (n, v, m) => do
    let (a, x) := splitAlias n
    return J.o [("a", .s a), ("spec", ← specJ x), ("m", .s (← modName m).str), ("maps", .a (← mapsJ v false))]
  let own := (r.eqs ++ r.geqs).filter fun e => e.line > 0 && !(e.info == sysDefault || e.info == sysIntro)
  let mains := own.filter fun e => e.home == ((g.name.str.splitOn "[").head?.getD "")
  return .o [("depth", .n i.depth), ("of", .s g.name.str), ("name", .s r.name.str), ("args", .a args.toList),
    ("parts", .a parts), ("rest", strs rest),
    ("eqs", .a (← (mains.extract 0 80).toList.mapM eqJ)), ("others", .n (own.size - mains.size))]

def nodeJ (n : RecNode) : J :=
  .o [("d", .n n.depth), ("k", .s n.kind), ("t", .s n.term), ("q", .s n.eqnText),
      ("h", .s ((n.eqn.map (·.home)).getD "")), ("l", .n ((n.eqn.map (·.line)).getD 0)),
      ("s", .a (n.binds.toList.map fun (x, t) => .a [.s x, .s t])),
      ("i", .s n.right), ("r", .s n.result), ("w", .s n.whole)]

/-- Words that begin a command at the start of a line: reading goes on there
after an error. -/
def starts : List String :=
  ["obj", "th", "bth", "dth", "view", "make", "open", "openr", "close", "red", "reduce", "cred", "show",
   "set", "select", "start", "apply", "parse", "***>", "theory", "object", "in"]

def recover (text : Array Char) (from' : Nat) : Nat := Id.run do
  let mut i := from'
  while i < text.size do
    if text[i]! == '\n' then
      let mut j := i + 1
      while j < text.size && !(" \t\n[(".contains text[j]!) do j := j + 1
      if starts.contains (String.mk (text.extract (i + 1) j).toList) then return i + 1
    i := i + 1
  return text.size

def linesTo (text : Array Char) (a b line : Nat) : Nat := Id.run do
  let mut n := line
  for i in [a:b] do if text[i]? == some '\n' then n := n + 1
  return n

/-- The result of the next item as JSON, or the empty text at the end. -/
@[export bobj_web_step]
def step : IO String := do
  let s ← webRef.get
  if h : s.next < s.snaps.size then
    webRef.set { s with next := s.next + 1 }
    return s.snaps[s.next].json
  if s.done then return ""
  let some old := (s.snaps.back?.map (·.state)) <|> s.base | throw (.userError "not started")
  let (c, se) ← restore old
  let src ← srcAt s.text old
  printed.set ""
  c.st.modify fun st => { st with rewrites := 0, depth := 0, turnoff2Eq := false, turnoff3Eq := false }
  c.recd.set { on := true }
  let p : P (Token × Bool × Bool) := do
    let t ← try peek catch e =>
      printErr e
      let line ← (io src.line.get : M Nat)
      let start ← (io src.pos.get : M Nat)
      return ({ (default : Token) with kind := .other, line, start }, false, true)
    if t.kind == .eof then return (t, true, false)
    if t.isKw "q" || t.isKw "quit" || t.isKw "eof" then return (t, true, false)
    try
      if !(← command) then syntaxErr (← peek)
      return (t, false, false)
    catch e =>
      if e.kind == .quit && !e.msg.isEmpty then putLn e.msg else printErr e
      return (t, false, true)
  let r ← runM c (p.run { src, se })
  match r with
  | .error e => throw (.userError e.msg)
  | .ok (_, true, _) =>
    webRef.set { s with done := true }
    return ""
  | .ok (tok, _, failed) =>
    let out := (← printed.get) ++ (← c.out.get)
    let toks ← src.toks.get
    let cur ← src.cur.get
    let seen ← src.pos.get
    let last := if cur == 0 then none else toks[cur-1]?
    let stop := (last.map (·.stop)).getD (max tok.start old.pos)
    -- where the next item begins
    let next := if failed then recover s.text (max stop (tok.start + 1)) else stop
    -- a line break counts when the character after it is read
    let line := linesTo s.text (old.pos - 1) (next - 1) old.line
    let col := 0
    let sess ← se.get
    let recd ← c.recd.get
    c.recd.set {}
    let ex (x : M (List (String × J))) : IO (List (String × J)) := do
      match ← runM c x with | .ok l => return l | .error _ => return []
    let mut extra := []
    if !failed then
      if ["obj", "object", "th", "theory", "bth", "dth", "make"].contains tok.image then
        if let some m := sess.cur then extra := extra ++ (← ex do return [("module", ← moduleJ m)])
      if ["open", "openr", "select"].contains tok.image then
        if let some m := sess.dyn <|> sess.cur then extra := extra ++ (← ex do return [("module", ← moduleJ m)])
      if tok.image == "view" then
        if let some (_, v) := sess.views.back? then
          extra := extra ++ (← ex do return [("view", ← viewJ v recd.given)])
    let tops := if failed then #[] else recd.insts
    if !tops.isEmpty then
      extra := extra ++ (← ex do return [("insts", .a (← (tops.extract (tops.size - min tops.size 24) tops.size).toList.mapM instJ))])
    if !recd.nodes.isEmpty && ["red", "reduce"].contains tok.image then
      extra := extra ++ [("steps", .a (recd.nodes.toList.map nodeJ)), ("more", .b recd.full)]
    if !recd.log.isEmpty then extra := extra ++ [("log", .s (clip recd.log 40000))]
    let st ← c.st.get
    let json := (J.o ([("key", .s tok.image), ("line", .n tok.line), ("from", .n tok.start), ("to", .n stop),
      ("out", .s (clip out 20000)), ("failed", .b failed), ("rewrites", .n st.rewrites)] ++ extra)).render
    let red := ["red", "reduce", "cred", "parse"].contains tok.image
    -- the terms of a reduction are not needed any more, unless it made a module
    let mods ← c.mods.get
    let state ← if red && s.forget && mods.size == old.mods.size then
        pure { old with se := { sess with term := none }, uid := ← c.uid.get, st, pos := next, line, col }
      else save c se next line col
    webRef.set { s with snaps := s.snaps.push { seen := max seen next, state, json }, next := s.next + 1 }
    return json

end Bobj.Web
