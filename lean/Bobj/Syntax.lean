import Bobj.Lexer
import Bobj.TermParser

/-! # The parser for commands and modules

As in the original, commands are executed while they are read. -/

namespace Bobj


structure Session where
  cur : Option ModId := none
  /-- the open module -/
  dyn : Option ModId := none
  last : Option ModId := none
  term : Option TermId := none
  stack : List TermId := []
  views : Array (String × ViewId) := #[]
  /-- parameters of the module that is being read -/
  para : Array (String × ModId) := #[]
  cobasisUpdated : Bool := true
  trace : Bool := false
  boolInclude : Bool := true
  time : Nat := 0
  timeChecked : Bool := false
  dir : System.FilePath := "."
  /-- the browser version has no files -/
  files : Bool := true
  deriving Inhabited

structure PCtx where
  src : Src
  se : IO.Ref Session

abbrev P := ReaderT PCtx M

def getS : P Session := do (← read).se.get
def modS (f : Session → Session) : P Unit := do (← read).se.modify f

/-! ## Reading tokens -/

/-- The `n`-th token after the current one, from 1. -/
partial def peekN (n : Nat) : P Token := do
  let r := (← read).src
  let k := (← r.cur.get) + n - 1
  let ts ← r.toks.get
  match ts[k]? with
  | some t => return t
  | none =>
    if let some t := ts.back? then if t.kind == .eof then return t
    let t ← r.lex
    r.toks.modify (·.push t)
    peekN n
def peek : P Token := peekN 1

/-- The token read last: `getToken(0)`. -/
def lastTok : P Token := do
  let r := (← read).src
  let k ← r.cur.get
  if k == 0 then return { (default : Token) with line := 1 }
  return (← r.toks.get)[k-1]!

def next : P Token := do
  let t ← peek
  if t.kind != .eof then (← read).src.cur.modify (· + 1)
  return t

/-- The next token is the reserved word or symbol `s`. -/
def Token.isKw (t : Token) (s : String) : Bool := t.kind == .kw && t.image == s
def Token.inKw (t : Token) (l : List String) : Bool := t.kind == .kw && l.contains t.image
def Token.isId (t : Token) : Bool := t.kind == .ident
def Token.idOrInt (t : Token) : Bool := t.kind == .ident || t.kind == .int

def err (msg : String) : P α := (fail .parse msg : M α)

def syntaxErr (t : Token) : P α :=
  err s!"Encountered \"{if t.kind == .eof then "<EOF>" else t.image}\" at line {t.line}, column {t.col}."

def isNext (s : String) : P Bool := return (← peek).isKw s

def accept (s : String) : P Bool := do
  if ← isNext s then discard next; return true
  return false

def expect (l : List String) : P Token := do
  let t ← peek
  if t.inKw l then next else syntaxErr t
def expect1 (s : String) : P Unit := discard (expect [s])

def ident : P Token := do
  let t ← peek
  if t.isId then next else syntaxErr t
def identOrInt : P Token := do
  let t ← peek
  if t.idOrInt then next else syntaxErr t
def intLit : P (Token × Nat) := do
  let t ← peek
  if t.kind == .int then return (← next, ((parseInt? t.image).getD 0).toNat) else syntaxErr t

/-- Run `x`; add `suffix` to the message of an error. -/
def located (x : P α) (suffix : P String) : P α := do
  try x
  catch e =>
    if e.kind == .quit || e.kind == .overflow then throw e
    let s ← suffix
    throw { e with kind := .parse, msg := e.msg ++ s }

def atLine (t : Token) : String := s!" at line {t.line}."
def atPos (t : Token) : String := s!" at line {t.line}, column {t.col}."
def atPos' (t : Token) : String := s!" at line {t.line}, column {t.col}"

/-! ## Session helpers -/

def sepLine : String := "=========================================="
def sep : P Unit := putLn sepLine
/-- Print the separator when reading a file. -/
def fsep : P Unit := do if (← read).src.file then sep
/-- Declarations are echoed only for an open module, in a file. -/
def echo (x : P String) : P Unit := do
  if (← getS).dyn.isSome && (← read).src.file then
    let s ← x
    sep
    putLn s

def modPool : P (IO.Ref (Array (MName × ModId))) := return (← readThe Ctx).pool
def saveModule (m : ModId) : P Unit := do
  let n ← modName m
  (← modPool).modify (putP · n m)
  modS fun s => { s with last := some m }
def getEnv : P Env := do
  (← (← modPool).get).mapM fun (n, m) => return (n, (← getMod m).ty)

def getProp (m : ModId) (k : String) : P (Option String) := return lookupP (← getMod m).props k
def setProp (m : ModId) (k v : String) : P Unit :=
  modMod m fun s => { s with props := putP s.props k v }
def dropProp (m : ModId) (k : String) : P Unit :=
  modMod m fun s => { s with props := s.props.filter (·.1 != k) }
def setView (m : ModId) (v : ViewId) : P Unit := modMod m fun s => { s with view := some v }

/-- Find a module by its name, also among the parameters. -/
def findModule (n : String) : P (Option ModId) := do
  if let some m := lookupP (← getS).para n then
    let m ← cloneMod m
    setProp m "parameter" n
    return some m
  if let some m := lookupP (← (← modPool).get) (.atom n) then return some (← cloneMod m)
  defaultModule n

/-- The annotated module when it is a parameter. -/
def annotateParam (m : ModId) : P ModId := do
  match ← getProp m "notation" with
  | some n => annotateModule m n (← getEnv)
  | none => return m

def cleanNamed (s : ModData) (n : String) : Array Op := s.ops.filter (·.cleanName == n)

/-! ## Names of operations -/

private def nameWords : List String :=
  ["obj", "th", "bth", "dth", "endo", "endth", "endb", "endd", "end", "pr", "protecting", "ex",
   "extending", "us", "using", "dsort", "dsorts", "subsort", "subsorts", "<", "->", "var", "vars",
   "is", "let", "||", "jbo", "ht", "weiv", "endview", "theory", "sh", "quit", "object", "define",
   "input"]
private def opWords : List String := nameWords ++
  ["sort", "sorts", "make", "parens", "include", "reduction", "inc", "including", "reduce", "time",
   "associative", "commutative", "idempotent", "gathering", "precedence", "identity"]
private def moreWords : List String :=
  ["+", "*", "eq", "q", "eof", "select", "show", "set", "trace", "on", "off", "full", "from", "of",
   "in", "apply", "within", "at", "print", "start"]

/-- The text of a word in a name, with the oddities of the original. -/
private def wordText (t : Token) : String :=
  if ["apply", "within", "at", "print", "start"].contains t.image then t.image
  else if t.image == "reduction" then "result " else t.image ++ " "

private def adjacent (a b : Token) : Bool := a.endLine == b.line && a.endCol + 1 == b.col

partial def opName : P String := do
  let mut r := ""
  let mut first := true
  repeat
    let t ← peek
    let p ← lastTok
    let glued := adjacent p t
    if t.idOrInt || t.isKw "," then
      r := (if glued then r.trim else r) ++ t.image ++ " "
    else if t.isKw "[" then
      let alpha := !r.trim.isEmpty && r.trim.back.isAlpha
      r := (if !alpha && glued then r.trim else r) ++ "[ "
    else if t.isKw "]" then r := (if glued then r.trim else r) ++ "] "
    else if t.inKw opWords || t.inKw moreWords then
      r := r ++ (if t.image == "object" then "quit " else wordText t)
    else if first then syntaxErr t
    else break
    discard next
    first := false
    if ← isNext "(" then
      -- `(NAME)` inside of a name
      let n ← peekN 2
      if n.idOrInt || n.isKw "[" || n.isKw "]" || n.isKw "," || n.inKw opWords || n.inKw moreWords then
        discard next
        let x ← opName
        expect1 ")"
        r := r ++ s!"( {x.trim} ) "
  return r

/-- `NAME` or `(NAME)` -/
def opNameParen : P String := do
  if ← accept "(" then
    let r ← opName
    expect1 ")"
    return r
  opName

/-- The name of an identity: stops at the next attribute. -/
partial def simpleOpName : P String := do
  let stop := ["strat", "strategy", "gather", "gathering", "]", "prec", "precedence", "assoc",
    "associative", "comm", "commutative", "idem", "idempotent", "ncong", ")"]
  let mut r := ""
  let mut first := true
  repeat
    let t ← peek
    if stop.contains t.image then break
    let glued := adjacent (← lastTok) t
    if t.isId || t.isKw "," then r := (if glued then r.trim else r) ++ t.image ++ " "
    else if t.kind == .int then r := r ++ t.image ++ " "
    else if t.inKw nameWords || t.inKw moreWords then r := r ++ wordText t
    else if first then syntaxErr t
    else break
    discard next
    first := false
    if ← accept "(" then
      let x ← opName
      expect1 ")"
      r := r ++ s!"( {x.trim} ) "
  if first then syntaxErr (← peek)
  return r

/-- The name of an operation in a renaming, which ends at a comma. -/
partial def opNameNoComma : P String := do
  let mut r := ""
  let mut first := true
  repeat
    let t ← peek
    if t.idOrInt then r := r ++ t.image ++ " "
    else if t.isKw "[" then
      discard next
      let x := (← opName).trim
      r := r ++ (if x.startsWith "[" && x.endsWith "]" then s!"[{x}] " else s!"[ {x} ] ")
      if !(← isNext "]") then syntaxErr (← peek)
    else if t.inKw opWords || t.isKw "+" || t.isKw "*" || t.isKw "q" then
      r := r ++ (if t.image == "object" then "quit " else wordText t)
    else if first then syntaxErr t
    else break
    discard next
    first := false
  return r

/-! ## Terms, collected as texts -/

private def termWords : List String :=
  ["<", "->", "dth", "end", "op", "is", "var", "vars", "with", "within", "apply", "print", "inc",
   "including", "reduction", "reduce", "sorts", "sort", "make", "eq", "in", "q", "let", "eof",
   "select", "show", "set", "trace", "on", "off", "full", "from", "of", "time", "rules", "||",
   "jbo", "associative", "commutative", "idempotent", "ht", "weiv", "endview", "gathering",
   "precedence", "theory", "sh", "quit", "input", "define", "identity", "object", "for", "+", "*"]

private def isTermTok (t : Token) : Bool :=
  t.idOrInt || t.kind == .float || t.inKw termWords || t.inKw [",", ":", "[", "]"]

private def lastWord (r : String) : String := ((r.trim.splitOn " ").getLast?.getD "").trim

/-- A run of tokens; words that are no tokens of the module are cut into tokens. -/
partial def termTokens (s : ModData) : P String := do
  let unknown (t : Token) : P Unit := err s!"Unknown token: {t.image}{atPos t}"
  let nat := s.sysSortNamed "Nat" "NAT"
  let int := s.sysSortNamed "Int" "INT"
  let float := s.sysSortNamed "Float" "FLOAT"
  let inModName (x : String) := s.name.containsToken x || s.protects.any (·.containsToken x)
  let mut r := ""
  let mut last : Option Token := none
  repeat
    let t ← peek
    if !isTermTok t then break
    discard next
    let near := match last with | some p => adjacent p t | none => false
    let x := t.image
    if t.isId then
      let mut y := x
      if !s.hasToken x then
        let isNum := match parseInt? x with | some n => if n < 0 then int else nat | none => false
        if !isNum && (s.sortNamed x).isEmpty then y := ((s.decompose x).map (·.trim)).getD x
      r := r ++ y ++ " "
    else if t.kind == .int then
      if !s.hasToken x && !(nat || float) && near then r := trimEnd r
      r := r ++ x ++ " "
    else if t.kind == .float then
      if !s.hasToken x && !float then unknown t
      r := r ++ x ++ " "
    else if x == "," || x == ":" then r := r ++ x ++ " "
    else if x == "[" then
      if near then
        let w := lastWord r
        let known := (s.hasToken w || inModName w) && !s.hasToken (w ++ "[")
        let quoted := match last with | some p => p.image == "," || p.image.startsWith "'" | none => false
        if !(known || (quoted && w != "[" && w != "")) then r := r.trim
      r := r ++ "[ "
    else if x == "]" then
      if near then
        let w := lastWord r
        let glue := if w == "]" || w == "" then !(s.hasToken w && !s.hasToken (w ++ "]"))
          else s.hasToken (w ++ "]")
        if glue then r := r.trim
      r := r ++ "] "
    else
      if !s.hasToken x then unknown t
      r := r ++ x ++ " "
    last := some t
  return r

partial def termText (s : ModData) : P String := do
  let mut r := ""
  let mut first := true
  repeat
    let t ← peek
    if isTermTok t then r := r ++ (← termTokens s).trim ++ " "
    else if t.isKw "(" then
      discard next
      let mut mid := "( "
      let mut empty := true
      repeat
        let u ← peek
        if u.isKw ")" && !empty then break
        if u.isKw "." && !((← read).src.file && (← peekN 2).isKw "(") then
          discard next
          if !s.hasToken "." then err s!"Unknown token: {u.image}{atPos u}"
          mid := mid ++ ". "
        else mid := mid ++ (← termText s)
        empty := false
      expect1 ")"
      r := r ++ mid ++ ") "
    else if t.isKw "." && (← read).src.file && (← peekN 2).isKw "(" then
      discard next
      r := r ++ ". "
    else if first then syntaxErr t
    else break
    first := false
  return r

def termOf (m : ModId) : P String := do termText (← getMod m)

/-! ## Module expressions -/

def modId : P String := return (← identOrInt).image

def startsModExpr (t : Token) : Bool := t.idOrInt || t.isKw "("

/-- Position after the parenthesis that closes the one at `n`. -/
private partial def afterParen (n : Nat) : P (Option Nat) := do
  let rec go (i depth : Nat) : P (Option Nat) := do
    let t ← peekN i
    if t.kind == .eof || i > n + 200 then return none
    if t.isKw "(" then go (i + 1) (depth + 1)
    else if t.isKw ")" then if depth == 1 then return some (i + 1) else go (i + 1) (depth - 1)
    else go (i + 1) depth
  go n 0

/-- Operations named `n` for the target of a view, or a term. -/
def opOrTerm (target : ModId) (name : String) (like : Option Op) : P (Op ⊕ TermId) := do
  let t ← getMod target
  let mut l := t.opsNamed (normalizeOp name)
  if l.size > 1 then
    match like with
    | some o =>
      l := l.filter fun x => x.args == o.args && x.res == o.res
      if l.size != 1 then err s!"module {t.name} has multiple operator {name}"
    | none => err s!"module {t.name} has no unique operator {name}."
  if let some o := l[0]? then return .inl o
  let mut st := ""
  for w in tokenize name do
    st := st ++ (if t.hasToken w then w else (t.decompose w).getD w) ++ " "
  match ← (tryOpt (parseTerm target st) : M _) with
  | some x => return .inr x
  | none =>
    if hasSub name "_" then err s!"module {t.name} has no operator {name}"
    let c := cleanNamed t name.trim
    if c.size != 1 then err s!"module {t.name} has no unique operator {name}"
    return .inl c[0]!

/-- The module whose parameters count: the parameters of a view, or the module. -/
def paramOwner (main : ModId) : P ModId := do
  match (← getMod main).view with
  | some v => return (← getView v).main.getD main
  | none => return main

/-- Replace the parameters that are given already in the module `m`. -/
def instParams (main m : ModId) (views : Array ViewId) (named : Bool := false) : P (ModId × Array ViewData) := do
  let names := (← getMod (← paramOwner main)).paraNames
  let mut m := m
  let mut used := #[]
  for i in [0:views.size] do
    let n := names[i]!
    let vname := (← getView views[i]!).name
    let v ← addNotation views[i]! n none (← getEnv)
    if named || (← getMod m).hasAnnotation n then
      let d ← getView v
      importModule m d.target
      m ← imgModule v m
      let a ← modName d.source
      let b ← if named then pure (MName.atom vname) else modName d.target
      m ← changeModuleName m a b ((← modName m).ch a b)
      used := used.push d
  return (m, used)

/-- The parameter at a position, in the source of a parameterized view if there is one. -/
def paramAt (main : ModId) (i : Nat) : P ModId := do
  let s ← getMod main
  match s.paraMods[i]? with
  | some m => return m
  | none => fail .mod s!"module {s.name} has no {i+1}-th parameter"

private def addOnce [BEq α] (a : Array α) (x : α) : Array α := if a.contains x then a else a.push x

/-- Keep the most special of overloaded operations, as `ViewDecl` does. -/
private def mostSpecial (s : ModData) (l : Array Op) : Array Op := Id.run do
  let mut pool : Array Op := #[]
  for o in l do
    let mut found := false
    for j in [0:pool.size] do
      if s.opLess pool[j]! o then
        pool := pool.set! j o
        found := true
      else if s.opLess o pool[j]! then found := true
    if !found then pool := pool.push o
  return pool

mutual

partial def sortRef (m : ModId) : P Srt := do
  let t ← identOrInt
  let s ← getMod m
  let none' : P Srt := err s!"No sort with name {t.image} was found in the module {s.name} at line {t.line}, column {t.endCol}."
  match cut? t.image "." with
  | some (n, ref) =>
    if let some x := s.sorts.find? (· == Srt.new n (.atom ref)) then return x
    if let some p := lookupP (← getS).para ref then
      let mn := (← modName p).annotate ref
      if let some x := s.sorts.find? (· == Srt.new n mn) then return x
    none'
  | none =>
    let l := s.sortNamed t.image
    if l.size == 1 then return l[0]!
    if l.isEmpty then none'
    else err s!"{l.size} sorts with name {t.image} was found in the module {s.name} at line {t.line}, column {t.endCol}."

partial def modExpr (md : Option ModId) : P ModId := do
  let m1 ← annotateParam (← modProduct md)
  if ← accept "+" then
    let m2 ← annotateParam (← modExpr md)
    let a ← getMod m1
    let b ← getMod m2
    let m ← newMod (max a.ty b.ty) (a.name.sum b.name)
    located (do protectedImport m m1; protectedImport m m2) (return atLine (← lastTok))
    return m
  return m1

partial def modProduct (md : Option ModId) : P ModId := do
  let m ← annotateParam (← modTerm md)
  if ← isNext "||" then
    err s!"products of modules are not supported{atLine (← peek)}"
  return m

partial def modTerm (md : Option ModId) : P ModId := do
  let m0 ← do
    if ← accept "(" then
      let m ← modExpr md
      expect1 ")"
      pure m
    else modRef md (← modId)
  let mut m := m0
  repeat
    if ← accept "*" then
      expect1 "("
      let base ← modName m
      let mut map := #[]
      repeat
        let (n, l) ← renameElt base m
        m := n
        map := l.foldl (fun a (x : String × String × String × String) =>
          match a.findIdx? (fun (y : String × _) => y.1 == x.1) with
          | some i => a.set! i x
          | none => a.push x) map
        if !(← accept ",") then break
      expect1 ")"
      let old ← modName m
      let new := old.ren map.toList
      m ← changeModuleName m old new new
    else if ← accept "[" then m ← instantiate md m
    else break
  return m

partial def modRef (md : Option ModId) (name : String) : P ModId := do
  if md.isSome then
    if let some p := lookupP (← getS).para name then
      setProp p "notation" name
      let m ← cloneMod p
      setProp m "parameter" name
      return m
  if let some m := lookupP (← (← modPool).get) (.atom name) then return ← cloneMod m
  if let some m ← (defaultModule name : M _) then return m
  if let some v := lookupP (← getS).views name then
    let m ← cloneMod (← getView v).target
    setView m v
    return m
  if let some md := md then
    let l := (← getMod md).sortNamed name
    if l.size == 1 then
      let so := l[0]!
      let m ← newMod (if so.isInitial then 0 else if so.isHidden then 2 else 1) (.atom name)
      protectedImport m (← createBool)
      addSort m so
      return m
  let t ← lastTok
  err s!"Unknown module: {name} at line {t.line}, column {t.endCol}."

/-- One renaming, with the pairs for the name of the module. -/
partial def renameElt (base : MName) (m : ModId) : P (ModId × Array (String × String × String × String)) := do
  let s ← getMod m
  if ← accept "sort" then
    let a ← sortRef m
    expect1 "to"
    let t ← ident
    let b := Srt.new t.image s.name a.kind
    let key (x : Srt) := s!"sort {x.name}.{x.mod.key}"
    return (← changeSort m base a b, #[(key a, key b, a.name, b.name)])
  expect1 "op"
  let nm : P String := do
    if ← accept "(" then
      let r ← opNameNoComma
      expect1 ")"
      return r
    opNameNoComma
  let a := (← nm).trim
  let ops := s.opsNamed a
  if ops.isEmpty then
    err s!"op {a} is not found in the module {s.name} at line {(← lastTok).line}"
  expect1 "to"
  let b ← nm
  let mut m := m
  let mut map := #[]
  for o in ops do
    let n ← o.rename o.name b
    m ← replaceOperation m base o n
    map := map.push (o.key, n.key, o.name, n.name)
  return (m, map)

/-- The arguments of a parameterized module, after `[`. -/
partial def instantiate (md : Option ModId) (m : ModId) : P ModId := do
  let start ← lastTok
  let main ← annotateParam (← cloneMod m)
  let mut mods : Array ModId := #[]
  let mut flags : Array (Option String) := #[]
  let mut views : Array ViewId := #[]
  repeat
    let i := mods.size
    let t ← peek
    let close ← if t.isKw "(" then afterParen 1 else pure none
    let after ← match close with | some n => some <$> peekN n | none => pure none
    let qualified := match after with | some u => u.isId && u.image.startsWith "." | none => false
    let dotted ← match close, after with
      | some n, some u => if u.isKw "." then return' ((← peekN (n + 1)).isKw "(") else return' false
      | _, _ => return' false
    if qualified || dotted then
      -- `(OP).MODULE` or `(OP).(MODULE EXPRESSION)`
      discard next
      let mut name := ""
      if dotted then name ← opName
      else
        repeat
          let u ← next
          if u.isKw ")" then break
          if u.isKw "(" then
            name := (if name.isEmpty then "" else name ++ " ") ++ s!" ( {← opName} ) "
            expect1 ")"
          else name := if name.isEmpty then u.image else name ++ " " ++ u.image
      if dotted then expect1 ")"
      let u ← next
      let (target, ref) ← do
        if dotted then
          expect1 "("
          let x ← modExpr md
          expect1 ")"
          pure (x, s!"({← modName x})")
        else
          let ref := u.image.drop 1
          match ← findModule ref with
          | some x => pure (x, ref)
          | none => err s!"No module has the name {ref} at line {u.line}, column {u.col}."
      let (m, v) ← located (do
        let source ← paramAt (← paramOwner main) i
        let s ← getMod source
        let ops := s.ops.filter (·.mod == s.name)
        if ops.size != 1 then fail .view s!"module {s.name} doesn't have a single operator"
        let mut o := ops[0]!
        let mut source := source
        if !(← isParameterized source) then
          let (x, used) ← instParams main source views
          source := x
          for d in used do
            o ← imgOp d o
            o ← o.ch (← modName d.source) (← modName d.target)
        let what ← opOrTerm target name (if i == 0 then none else some o)
        let vname ← match what with
          | .inr t => if o.isConst then pure s!"({← strT t}).{ref}" else pure s!"({name.trim}).{ref}"
          | .inl _ => pure s!"({name.trim}).{ref}"
        let v ← newView vname source target
        match what with
        | .inl b => addOpMap v o b
        | .inr t =>
          if !o.isConst then fail .view s!"{name} is not a constant"
          addTrans v (← mk0 o) t
        validate v
        setView target v
        return (target, v)) (return " " ++ atPos' u)
      mods := mods.push m
      flags := flags.push none
      views := views.push v
    else if t.isKw "view" then
      let source ← located (do
        let p ← paramAt main i
        return (← instParams main p views (named := ← isParameterized p)).1)
        (return s!" at line {(← lastTok).line}, column {(← lastTok).endCol}.")
      let x ← localView md source
      mods := mods.push x
      flags := flags.push none
      views := views.push (← getMod x).view.get!
    else
      let x ← modExpr md
      let flag ← getProp x "parameter"
      if flag.isSome then dropProp x "parameter"
      let u ← lastTok
      let v ← located (do
        let owner ← paramOwner main
        let mut p ← paramAt owner i
        if i > 0 && !(← isParameterized p) then p := (← instParams main p views).1
        let v ← match (← getMod x).view with
          | some v =>
            if i == 0 && (← modName (← getView v).source) != (← modName p) then
              fail .mod s!"the view is defined on {← modName (← getView v).source}, not on {← modName p}"
            pure v
          | none =>
            let some v ← viewFor x p
              | fail .mod s!"{← modName x} is not an instance of {← modName p}"
            setView x v
            pure v
        if i == 0 then
          let v ← addNotation v (← getMod owner).paraNames[i]! none (← getEnv)
          validate v
          return v
        return v) (return " " ++ atPos' u)
      mods := mods.push x
      flags := flags.push flag
      views := views.push v
    if !(← accept ",") then break
  expect1 "]"
  located (do
    if let some v := (← getMod main).view then
      if (← getView v).main.isSome then
        let v ← instanceView v mods flags (← getEnv)
        let m := (← getView v).target
        setView m v
        return m
    let high ← match md with
      | some md => (← getMod md).paraMods.anyM fun p => isParameterized p
      | none => pure false
    instanceBy main mods flags (← getEnv) high)
    (return s!" at line {start.line}, column {start.endCol}.")
where return' (b : Bool) : P Bool := pure b

/-- `op a to b .` in a view -/
partial def viewOp (v : ViewId) (quals : Bool) (warn : Bool) : P Unit := do
  let t1 ← lastTok
  let nm : P (String × Option String) := do
    if ← accept "(" then
      let r ← termOf (← getView v).tmodule
      expect1 ")"
      if quals && (← peek).isId then
        let t ← next
        if !t.image.startsWith "." then err s!"expect .  at line {t.line} column {t.col}."
        return (r, some (t.image.drop 1))
      return (r, none)
    return (← opName, none)
  let (n1, q1) ← nm
  expect1 "to"
  let t2 ← lastTok
  let (n2, q2) ← nm
  expect1 "."
  let d ← getView v
  let src ← getMod d.source
  let tgt ← getMod d.target
  let within (l : Array Op) (q : Option String) := match q with
    | some q => l.filter (·.mod.isAtomOf q)
    | none => l
  let many (n : String) (s : ModData) (t : Token) : P Unit :=
    err s!"Multiple operations with the name {n} in the module {s.name} at line {t.line} column {t.col}."
  let ops1 := within (src.opsNamed n1.trim) q1
  if ops1.size > 1 then many n1 src t1
  let addOps (a b : Op) : P Unit := located (addOpMap v a b) (return atLine t1)
  if let some a := ops1[0]? then
    let mut ops2 := within (tgt.opsNamed n2.trim) q2
    if ops2.size > 1 then
      ops2 := mostSpecial tgt ops2
      if ops2.size > 1 then many n2 tgt t2
    match ops2[0]? with
    | some b =>
      if warn && d.opOf a == some b then
        sep
        putLn s!"Warning: duplicate mapping from {a.cleanName} to {b.cleanName} at line {t2.line} column {t2.col}."
      addOps a b
    | none =>
      match ← (tryOpt (parseTerm d.tmodule n2) : M _) with
      | some t =>
        if !a.isConst then
          err s!"{n1.trim} is not a constant in the module {src.name}{atPos' t2}"
        addTrans v (← mk0 a) t
      | none =>
        let l := cleanNamed tgt n2.trim
        if l.size != 1 then err s!"Unresolvable tokens {n2.trim}{atPos' t2}"
        addOps a l[0]!
  else
    let left ← (tryOpt (parseTerm d.smodule n1) : M _)
    let right ← if left.isSome then (tryOpt (parseTerm d.tmodule n2) : M _) else pure none
    let lop := if left.isNone then (let l := cleanNamed src n1.trim; if l.size == 1 then l[0]? else none) else none
    let rop := if right.isNone then (let l := cleanNamed src n2.trim; if l.size == 1 then l[0]? else none) else none
    let ok ← (tryOpt (do
      match left, right, lop, rop with
      | some l, some r, _, _ => addTrans v l r
      | some l, _, _, some r => addTrans v l (← mk0 r)
      | _, some r, some l, _ => addTrans v (← mk0 l) r
      | _, _, some l, some r => addOpMap v l r
      | _, _, _, _ => fail .view "") : M _)
    if ok.isNone then
      let no (n : String) (s : ModData) (t : Token) : P Unit :=
        err s!"No operations with the name \"{n.trim}\" in the module {s.name} at line {t.line} column {t.col}."
      if left.isNone then no n1 src t1
      if right.isNone then no n2 tgt t2
      err s!"No parse  at line {t1.line} column {t1.col}."

/-- For the browser version: all that is in the view now was written down. -/
partial def noteGiven (v : ViewId) : P Unit := do
  if ← recording then
    let d ← getView v
    modRec fun r => { r with given := r.given.push (v, d.sortMap.size, d.opMap.size, d.trans.size) }

/-- The declarations of a view. -/
partial def viewBody (v : ViewId) (isLocal : Bool) : P Unit := do
  repeat
    let d ← getView v
    if (← accept "var") || (← accept "vars") then
      let mut names := #[← ident]
      while (← peek).isId do names := names.push (← next)
      expect1 ":"
      let so ← sortRef d.source
      expect1 "."
      for n in names do
        located (do addViewVar v (← newVar n.image so)) (return atPos n)
    else if ← accept "sort" then
      let t ← lastTok
      let a ← sortRef d.source
      expect1 "to"
      let b ← sortRef d.target
      expect1 "."
      if !isLocal && d.sortOf a == some b then
        sep
        putLn s!"Warning: duplicate mapping from {a.name} to {b.name} at line {t.line}"
      located (addSortMap v a b) (return atLine t)
    else if ← accept "op" then viewOp v isLocal (!isLocal)
    else break

partial def localView (md : Option ModId) (source : ModId) : P ModId := do
  expect1 "view"
  expect1 "to"
  let target ← modExpr md
  expect1 "is"
  let v ← newView "" source target
  viewBody v true
  noteGiven v
  discard <| expect ["end", "endv", "weiv", "endview"]
  let t ← lastTok
  located (validate v) (return atPos t)
  setView target v
  return target
end

/-- The parameters `X Y :: M, Z :: N` up to `]`. -/
partial def parameters (m : ModId) : P Unit := do
  repeat
    let mut names := #[]
    while (← peek).idOrInt do names := names.push (← next)
    expect1 "::"
    let p ← modExpr (some m)
    for t in names do
      located (addParameter m t.image p (← getEnv)) (return s!" at line {t.line}, column {t.endCol}.")
      modS fun s => { s with para := putP s.para t.image p }
    if !(← accept ",") then break
  expect1 "]"

def viewDecl : P ViewId := do
  let t ← identOrInt
  let mut pm : Option ModId := none
  if ← accept "[" then
    let m ← newMod 1 (.atom s!"parameter-module-in-view{t.image}")
    parameters m
    pm := some m
  expect1 "from"
  let source ← modExpr pm
  expect1 "to"
  let mut target ← modExpr pm
  let mut views := none
  if ← accept "with" then
    expect1 "["
    let sd ← getMod source
    let td ← getMod target
    let mut mods := #[]
    let mut vs := #[]
    repeat
      let i := mods.size
      let u ← lastTok
      let here : P String := return s!" at line {u.line} column {u.col}"
      let p ← located (paramAt target i) here
      let x ← localView pm p
      let v := (← getMod x).view.get!
      vs := vs.push (← renameView v "")
      let v ← located (do
        let some a := sd.paraNames[i]? | fail .mod s!"module {sd.name} has no {i+1}-th parameter"
        addNotation v a td.paraNames[i]? (← getEnv)) here
      let y := (← getView v).target
      setView y v
      mods := mods.push y
      if !(← accept ",") then break
    expect1 "]"
    let u ← lastTok
    let new ← located (do instanceBy target mods (mods.map fun _ => none) (← getEnv) false)
      (return s!" at line {u.line} column {u.col}")
    modMod new fun s => { s with
      name := td.name, paraNames := s.paraNames ++ sd.paraNames
      paraMods := s.paraMods ++ sd.paraMods, levels := some #[sd.paraNames.size] }
    target := new
    views := some vs
  expect1 "is"
  let v ← newView t.image source target
  if let some p := pm then modView v fun d => { d with main := some p }
  viewBody v false
  noteGiven v
  located (do
    if let some l := views then
      modView v fun d => { d with views := l }
      recordView v
    validate v) (return atPos (← lastTok))
  return v

@[export bobj_module_expr_name]
def moduleExprNameImpl (m : ModId) (s : String) : M MName := do
  let src ← (io (Src.new s false) : M Src)
  let se ← IO.mkRef ({} : Session)
  let r ← (modExpr (some m)).run { src, se }
  modName r

/-! ## Declarations -/

/-- Copy of `m` under the name `n`, as in `pr n is m`. -/
def aliasModule (m : ModId) (n : String) : P ModId := do
  let m ← match ← getProp m "notation" with
    | some k =>
      let old ← modName m
      changeModuleName m old (old.annotate k) (old.annotate k)
    | none => pure m
  let old ← modName m
  let new := MName.atom n [old]
  changeModuleName m old new new

partial def importDecl (m : ModId) (kind : String) : P Unit := do
  if (← peek).isId && (← peekN 2).isKw "is" then
    let t ← next
    discard next
    let x ← modExpr (some m)
    located (do
      echo (return s!"{if kind == "protecting" then kind else "using"} {t.image} is {← modName x}")
      let x ← aliasModule x t.image
      protectedImport m x
      saveModule x) (return atLine (← lastTok))
  else
    while startsModExpr (← peek) do
      let x ← modExpr (some m)
      located (do
        let x ← annotateParam x
        match kind with
        | "protecting" => protectedImport m x
        | "extending" => extendedImport m x
        | _ => usedImport m x
        echo (return s!"{kind} {← modName x}")) (return atLine (← lastTok))
    if kind == "including" then
      if ← accept "with" then while (← peek).isId do discard next
  expect1 "."

def sortsDecl (m : ModId) : P Unit := do
  let s ← getMod m
  while (← peek).idOrInt do
    let t ← next
    let so := Srt.new t.image s.name (if s.ty == 2 then .hidden else if s.ty == 0 then .initial else .plain)
    addSort m so
    discard <| (tryOpt (addSubsort m univSort so) : M _)
  expect1 "."

def subsortDecl (m : ModId) : P Unit := do
  let t ← lastTok
  let sorts : P (Array Srt) := do
    let mut l := #[← sortRef m]
    while (← peek).idOrInt do l := l.push (← sortRef m)
    return l
  let mut small ← sorts
  repeat
    expect1 "<"
    let big ← sorts
    located (do for a in small do for b in big do addSubsort m b a) (return atLine t)
    small := big
    if !(← isNext "<") then break
  expect1 "."

def varDecl (m : ModId) : P Unit := do
  let mut names := #[]
  while (← peek).isId || (← isNext "q") do names := names.push (← next)
  if names.isEmpty then syntaxErr (← peek)
  expect1 ":"
  let so ← sortRef m
  expect1 "."
  for t in names do located (do addVar m (← newVar t.image so)) (return atPos t)
  echo do
    let l := " ".intercalate (names.toList.map (·.image))
    return s!"{if names.size > 1 then "vars" else "var"} {l} : {so.name}"

def varImport (m : ModId) : P Unit := do
  let t ← lastTok
  let name ← if (← peek).idOrInt then some <$> modId else pure none
  expect1 "."
  echo (return match name with | some n => s!"vars-of {n}" | none => "vars-of")
  let from? ← match name with
    | some n => pure (lookupP (← (← modPool).get) (.atom n))
    | none => return' ((← getS).dyn <|> (← getS).last)
  let some x := from? | err s!"no module {name.getD "null"} is found{atPos t}"
  located (do for v in (← getMod x).vars do addVar m v) (return atPos t)
where return' (o : Option ModId) : P (Option ModId) := pure o

/-- One attribute of an operation declaration. -/
def opProperty (ops : Array Op) (m : ModId) : P Unit := do
  let s ← getMod m
  let t ← next
  let each (f : Op → M Unit) : P Unit := located (do for o in ops do f o) (return atPos (← lastTok))
  if t.isKw "ncong" then each fun o => modAttr o fun a => { a with behavioral := false }
  else if t.inKw ["assoc", "associative"] then each (setAssocS · s)
  else if t.inKw ["comm", "commutative"] then each (setCommS · s)
  else if t.inKw ["idem", "idempotent"] then each setIdem
  else if t.inKw ["idr:", "id:", "identity"] then
    let n ← if ← accept "(" then do
        let n ← simpleOpName
        expect1 ")"
        pure n
      else simpleOpName
    let ids := s.constsNamed n.trim
    for o in ops do
      let mut found := false
      for i in ids do
        if (← (tryOpt (setIdentity o i s) : M _)).isSome then
          found := true
          break
      if !found then err s!"Can't set identity for the operation {o.name}{atPos (← lastTok)}"
  else if t.inKw ["prec", "precedence"] then
    let (_, n) ← intLit
    each fun o => modAttr o fun a => { a with prio := n }
  else if t.isKw "memo" then return
  else if t.isId && ["gather", "gathering", "strat", "strategy"].contains t.image then
    let gather := t.image.startsWith "g"
    expect1 "("
    let mut l := #[]
    repeat
      let u ← peek
      if u.isKw ")" then break
      if u.isKw "," then discard next; continue
      let u ← identOrInt
      if gather then
        if !["E", "e", "&"].contains u.image then err s!"expect E e &{atPos u}"
      else if (parseInt? u.image).isNone then err s!"expect a natural number {atPos u}"
      l := l.push u.image
    expect1 ")"
    if gather then each (setGather · l)
    else each fun o => modAttr o fun a => { a with strategy := some (l.map fun x => ((parseInt? x).getD 0)) }
  else if t.isId then err s!"expect gather or gathering or strat or strategy{atPos t}"
  else syntaxErr t

def opDecl (m : ModId) (kind : String) : P Unit := do
  let start ← lastTok
  let s ← getMod m
  let mut names := #[]
  if kind == "ops" then
    repeat
      if ← isNext ":" then break
      if ← accept "(" then
        names := names.push (← opName)
        expect1 ")"
      else names := names ++ tokenize (← opName)
  else
    if ← accept "(" then
      let n ← opName
      expect1 ")"
      names := #[if kind == "op-as" then s!"( {n} ) " else n]
    else names := #[← opName]
  expect1 ":"
  let mut args := #[]
  while (← peek).idOrInt do args := args.push (← sortRef m)
  expect1 "->"
  let res ← sortRef m
  let mut ops := #[]
  for n in names do
    if s.hasOperation n args res then
      sep
      putLn s!"Warning: operation {if kind == "op" then n.trim else n} is already defined at line {start.line}"
      if kind != "op" then continue
    ops := ops.push (← located (newOp n args res (some s.name)) (return atLine start))
  if kind == "op-as" then
    while !(← isNext "[") && !(← isNext ".") do discard next
  if ← accept "[" then
    repeat
      opProperty ops m
      if ← accept "]" then break
  expect1 "."
  located (do
    for o in ops do addOpEqs m o
    if kind != "op-as" then
      echo do
        let s ← getMod m
        let mut r := if kind == "ops" then "ops " else ""
        for i in [0:ops.size] do
          let o := ops[i]!
          if kind == "ops" then
            if i + 1 < ops.size then r := r ++ o.name ++ " "
            else r := r ++ (← s.opStr o).drop 3
          else r := r ++ (if i > 0 then "\n" else "") ++ (← s.opStr o)
        return r) (return atLine start)

def letDecl (m : ModId) : P Unit := do
  let t ← identOrInt
  let u ← ident
  if u.image != "=" then err s!"Expect \"=\"  at line {u.line}, column {u.col}."
  let st ← termOf m
  try
    let x ← parseTerm m st
    let o ← newOp t.image #[] (← getT x).sort (some (← modName m))
    addOp m o
    let e ← newEqn (← mkT (← getMod m) o #[]) x
    addEquation m { e with home := (← modName m).str, line := u.line }
    echo (return s!"let {t.image} = {st}")
  catch e =>
    if e.kind == .quit || e.kind == .overflow then throw e
    err s!"{e.msg}{if e.kind == .term then "\n" else ""}at line {u.line}."
  expect1 "."

/-- Cut `left SEP right [if condition]` at the top level. -/
def cutStatement (st sp : String) : Option Nat × Option Nat := Id.run do
  let c := st.toList.toArray
  let find (i : Nat) (p : String) : Bool := Id.run do
    let mut k := i
    for x in p.toList do
      if c[k]? != some x then return false
      k := k + 1
    return true
  let mut i := 0
  let mut depth : Int := 0
  let mut l := none
  while i < c.size do
    if c[i]! == '(' then depth := depth + 1; i := i + 1
    else if c[i]! == ')' then depth := depth - 1; i := i + 1
    else if find i sp then
      if depth == 0 then l := some i
      i := i + sp.length
    else if find i " if " then
      let mut later := false
      for k in [i:c.size] do if find k " then " then later := true; break
      if depth == 0 && !later then return (l, some i)
      i := i + 4
    else i := i + 1
  return (l, none)

private def parsePart (st what : String) (line : Nat) (whole : String) (x : M TermId) : P TermId := do
  let _ := st
  try x
  catch e =>
    if e.kind != .term then throw e
    if e.msg.startsWith "multiple parsing results" then
      let rest := match cut? e.msg "\n" with | some (_, r) => "\n" ++ r | none => ""
      err s!"format:There are {e.count} parses for {what} at line {line}:\n   {whole}\nThe first 2 parse trees are:{rest}"
    else err s!"format:no parse for {what} at line {line}:\n   {whole}"

def equationDecl (m : ModId) : P Unit := do
  let name ← if ← accept "[" then do
      let t ← ident
      expect1 "]"
      pure (some t.image)
    else pure none
  let k ← expect ["eq", "cq", "ceq"]
  let conditional := k.image != "eq"
  let st ← termOf m
  let whole := s!"{if conditional then "cq" else "eq"} {st}"
  let (l, r) := cutStatement st " = "
  let left := match l with | some l => st.take l | none => ""
  let rest := match l with | some l => st.drop (l + 3) | none => st.drop 2
  let right := match l, r with
    | some l, some r => (st.take r).drop (l + 3)
    | _, _ => rest
  let cond := match r with | some r => st.drop (r + 4) | none => ""
  if left.isEmpty || right.isEmpty then
    err s!"format:No parse for the equation at line {k.line}:\n   {whole}"
  let lt ← parsePart left "LHS of equation" k.line whole (parseTerm m left)
  let rt ← parsePart right "RHS of equation" k.line whole do parseTermAs m right (← getT lt).sort
  let ct ← if cond.isEmpty then pure none
    else some <$> parsePart cond "the condition of equation" k.line whole (parseTerm m cond)
  let mn := (← modName m).str
  let e := { (← newEqn lt rt ct mn) with name, home := mn, line := k.line }
  let warn (nl : String) (msg : String) : P Unit := do
    sep
    putLn s!"Warning at line {k.line}:{nl}\n{msg}The equation will be ignored for rewriting."
    pushGeneral m e
  let extra (t u : TermId) : P Bool := do
    let vs ← varsOf u
    return (← varsOf t).any (!vs.contains ·)
  let condMsg := "The condition has variables not in the LHS. \n"
  let isVar := (← getT lt).isVar
  if isVar && ct.isNone then
    warn "" "The left term is a variable. "
  else if ← extra rt lt then warn " " "The RHS has variables not in the LHS. \n"
  else if let some c := ct then
    if ← extra c lt then warn (if isVar then " " else "") condMsg
    else
      addEquation m e
      if !isVar then echo (return format (← eqnStr e))
  else
    addEquation m e
    if conditional then
      sep
      putLn s!"Warning at line {k.line}:\nuse \"cq\" for an unconditional equation."
      putLn s!"   {← eqnStr e}"
    else echo (return format (← eqnStr e))
  expect1 "."

def membershipDecl (m : ModId) : P Unit := do
  let t ← lastTok
  let st ← termOf m
  let (l, r) := cutStatement st " : "
  let l := l.getD 0
  let x ← parsePart st "the term" t.line s!"mb {st}" (parseTerm m (st.take l))
  let c ← match r with
    | some r => some <$> parsePart st "the term" t.line s!"mb {st}" (parseTerm m (st.drop (r + 4)))
    | none => pure none
  let sn := match r with | some r => (st.take r).drop (l + 3) | none => (st.drop (l + 2)).trim
  let s ← getMod m
  let sorts := s.sortNamed sn
  if sorts.isEmpty then
    err s!"No sort with name {t.image} was found in the module {s.name} at line {t.line}."
  if sorts.size > 1 then
    err s!"{sorts.size} sorts with name {t.image} was found in the module {s.name} at line {t.line}."
  let vs ← varsOf x
  let mut wrong := false
  if let some c := c then
    for v in ← varsOf c do
      if !vs.contains v then
        putLn s!"Warning at line {t.line}: \nThe condition has variables not in the term. \nThe membership definition will be ignored for rewriting."
        wrong := true
  let sup := (← getT x).sort
  let sub := sorts[0]!
  if !wrong then
    if !s.isSub sub sup then err s!"{sub.name} is not a subsort of {sup.name} at line {t.line}."
    discard <| (tryOpt do
      let so ← mk0 (← newOp sn #[] univSort (some mBOBJ))
      let right ← mkT s (← setsortOp) #[so, x]
      let left ← if (← getT x).isVar then do
          let o ← newOp s!"r:{sup.name}>{sub.name}(_)" #[sup] sub (some mBOBJ)
          modAttr o fun a => { a with info := "system-retract" }
          mkT s o #[x]
        else pure x
      let e ← newEqn left right c
      addEquation m { e with home := (← modName m).str, line := t.line } : M _)
  expect1 "."

def defDecl (m : ModId) : P Unit := do
  let t ← ident
  expect1 "is"
  let x ← modExpr (some m)
  expect1 "."
  located (do
    let a := (← getMod x).principal
    let b := Srt.new t.image (← modName m)
    let x ← changeSort x (← modName x) a b
    let n := MName.atom t.image
    let x ← changeModuleName x (← modName x) n n
    importModule m x
    if a.sys && a.name == "Id" then
      modMod m fun s => { s with qid := some ((s.qid.getD #[]).push b) }) (return s!", at line {t.line}.")

def printComment (t : Token) : P Unit := do
  fsep
  putLn s!"***> {t.image}"

/-- One declaration in a module; false if there is none. -/
def modElt (m : ModId) : P Bool := do
  let t ← peek
  if t.isKw "[" then equationDecl m; return true
  if t.kind == .comment then discard next; printComment t; return true
  if t.kind != .kw then return false
  let take (x : P Unit) : P Bool := do discard next; x; return true
  match t.image with
  | "pr" | "protecting" => take (importDecl m "protecting")
  | "ex" | "extending" => take (importDecl m "extending")
  | "us" | "using" | "inc" | "including" => take (importDecl m "including")
  | "sort" | "sorts" => take (sortsDecl m)
  | "dsort" | "dsorts" => take do
    let s ← getMod m
    if s.ty != 2 then err s!"\"dsort\" only can be used in bth,{atPos t}"
    while (← peek).isId do addSort m (.new (← next).image s.name)
    expect1 "."
  | "subsort" | "subsorts" => take (subsortDecl m)
  | "var" | "vars" => take (varDecl m)
  | "vars-of" => take (varImport m)
  | "op" | "ops" | "op-as" => take (opDecl m t.image)
  | "eq" | "cq" | "ceq" => equationDecl m; return true
  | "dfn" | "define" => take (defDecl m)
  | "let" => take (letDecl m)
  | "mb" => take (membershipDecl m)
  | _ => return false

/-- `NAME[PARAMETERS] is DECLARATIONS` -/
partial def moduleDecl (ty : Nat) : P ModId := do
  let m ← newMod ty (.atom (← modId))
  if (← getS).boolInclude then importModule m (← createBool)
  let mut levels := #[]
  while ← accept "[" do
    parameters m
    levels := levels.push (← getMod m).paraNames.size
  if !levels.isEmpty then modMod m fun s => { s with levels := some levels }
  if ← (← getMod m).paraMods.anyM fun p => isParameterized p then
    let b ← (← modPool).get
    -- short names (`pr B is ...`) of other modules stay out: they are worked out
    -- again for every instance, and may have the same name here
    let b := b.filter fun (n, _) => !(n.isAtom && !n.subs.isEmpty)
    modMod m fun s => { s with bindings := some b }
  expect1 "is"
  if !(← modElt m) then syntaxErr (← peek)
  while ← modElt m do pure ()
  return m

end Bobj
