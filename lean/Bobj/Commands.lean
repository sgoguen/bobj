import Bobj.Syntax

/-! # Commands -/

namespace Bobj

def now : P Nat := (io IO.monoMsNow : M Nat)

/-- The open module, or else the current one, or else `BOOL`. -/
def workModule : P ModId := do
  let s ← getS
  match s.dyn <|> s.cur with
  | some m => return m
  | none =>
    putLn "Warning: no module input yet, use BOOL instead"
    createBool

def optDot : P Unit := discard (accept ".")

/-- `obj`, `th`, `bth` and `dth` -/
def defineModule (ty : Nat) (word : String) (ends : List String) : P Unit := do
  cleanCache
  modS fun s => { s with dyn := none, para := #[] }
  let m ← moduleDecl ty
  discard <| expect ends
  let n ← modName m
  if (← read).src.file then
    sep
    putLn s!"{word} {n}"
  if (lookupP (← (← modPool).get) n).isSome then putLn s!"Warning: redefining module {n}"
  saveModule m
  modS fun s => { s with cur := some m, cobasisUpdated := true, para := #[] }

def makeModule : P Unit := do
  cleanCache
  modS fun s => { s with dyn := none, para := #[] }
  let t ← ident
  expect1 "is"
  let m ← modExpr none
  discard <| expect ["endm", "end"]
  fsep
  if (← read).src.file then putLn s!"make {t.image}"
  let x ← getMod m
  let r ← newMod x.ty (.atom t.image)
  importModule r m
  modMod r fun s => { s with
    protects := s.protects ++ x.protects, extends_ := s.extends_ ++ x.extends_, uses := s.uses ++ x.uses
    paraNames := x.paraNames, paraMods := x.paraMods, levels := x.levels
    bindings := x.bindings <|> s.bindings }
  saveModule r
  modS fun s => { s with cur := some r, cobasisUpdated := true, dyn := none }

def viewCommand : P Unit := do
  modS fun s => { s with dyn := none, para := #[] }
  let v ← viewDecl
  discard <| expect ["endv", "end", "weiv", "endview"]
  modS fun s => { s with para := #[] }
  let t ← lastTok
  located (validate v) (return atPos t)
  let n := (← getView v).name
  sep
  putLn s!"{if (lookupP (← getS).views n).isSome then "Warning: redefining view" else "view"} {n}"
  modS fun s => { s with views := putP s.views n v }

def openCommand (word : String) : P Unit := do
  cleanCache
  let copy (m : ModId) : P ModId := do
    if word == "open" then return ← cloneMod m
    setProp m "save" ""
    return m
  if ← accept "." then
    match (← getS).cur with
    | none => putLn "Error: no last module"
    | some m => do
      let m ← copy m
      modS fun s => { s with dyn := some m }
    fsep
    if (← read).src.file then putLn word
    return
  let m ← modExpr none
  expect1 "."
  let n ← modName m
  let old := (← getS).dyn
  let new ← copy m
  modS fun s => { s with dyn := some new }
  if word == "openr" then
    fsep
    if (← read).src.file then putLn s!"openr {n}"
    return
  match old with
  | some d =>
    let k ← modName d
    sep
    putLn s!"Warning: module {k} is closed"
    putLn s!"{if k == n then "reopen" else "open"} {n}"
  | none =>
    fsep
    if (← read).src.file then putLn s!"open {n}"

def selectCommand : P Unit := do
  let t ← lastTok
  cleanCache
  modS fun s => { s with cobasisUpdated := true }
  let m ← modExpr none
  expect1 "."
  let n ← modName m
  match (← getS).dyn with
  | some d =>
    sep
    let k ← modName d
    if k == n then
      putLn s!"Warning: select open module {n} at line {t.line}"
      putLn "select command is ignored"
    else
      putLn s!"Warning: select module {n} when module {k} is open at line {t.line}"
      putLn s!"module {k} is closed"
      modS fun s => { s with dyn := none, cur := some m }
      putLn s!"select {n}"
  | none =>
    modS fun s => { s with cur := some m }
    fsep
    if (← read).src.file then putLn s!"select {n}"

def closeCommand : P Unit := do
  match (← getS).dyn with
  | none => putLn "Warning: all modules are closed"
  | some d =>
    modMod d fun s => { s with mask := #[] }
    if (← getProp d "save").isSome && (← modName d).isAtom then
      saveModule d
      dropProp d "save"
      modS fun s => { s with cur := some d }
    modS fun s => { s with dyn := none }
    fsep
    if (← read).src.file then putLn "close"
    modS fun s => { s with cobasisUpdated := true }

/-- Print an error of the term parser as the commands do. -/
def termError (e : Err) (pre : String := "") : P Unit := do
  let l := (← lastTok).line
  putLn s!"{e.msg}{if e.count > 0 then "\n" else pre}at line {l}."

def parseCommand : P Unit := do
  let m ← workModule
  let st ← termOf m
  expect1 "."
  fsep
  if (← read).src.file then putLn s!"parse: {format st 13}"
  try
    let t0 ← now
    let t ← parseTerm m st
    putLn s!"time: {(← now) - t0}ms"
    putLn "result:"
    putLn (← structT (← getMod m) t false)
  catch e =>
    if e.kind != .term then throw e
    sep
    termError e

def reduceCommand : P Unit := do
  cleanCache
  let mut target := none
  if ← isNext "in" then
    discard next
    let name ← if (← peek).isId && (← peekN 2).isKw "is" then do
        let t ← next
        discard next
        pure (some t.image)
      else pure none
    let m ← modExpr none
    if let some n := name then
      let c ← cloneMod m
      modMod c fun s => { s with name := .atom n }
      saveModule c
    cleanCache
    modS fun s => { s with dyn := some m }
    expect1 ":"
    target := some m
  let m ← match target with | some m => pure m | none => workModule
  let st ← termOf m
  expect1 "."
  try
    let t0 ← now
    let t ← parseTerm m st
    modS fun s => { s with term := some t }
    let t1 ← now
    let n := (← modName m).str
    sep
    putLn s!"reduce in {n} : {format (← strT t) (9 + n.length)}"
    (flush : M Unit)
    let g ← Engine.new m
    modSt fun s => { s with nonterm := false }
    let r ← g.reduce t
    let so := (← getT r).sort.name
    let so := match cut? so "." with | some (a, _) => a | none => so
    putLn s!"result {so}: {format (← strT r true) (9 + (← getT r).sort.name.length)}"
    putLn s!"rewrite time: {(← now) - t1}ms       parse time: {t1 - t0}ms"
    if (← getSt).nonterm then putLn "Warning: non-termination corrected"
  catch e =>
    if e.kind != .term then throw e
    sep
    termError e

def credCommand : P Unit := do
  if ← accept "with" then err "\"cred with\" is not supported"
  let m ← workModule
  let st ← termOf m
  expect1 "."
  try
    if hasSub st " if " then err "\"cred\" with a condition is not supported"
    let t0 ← now
    let t ← parseTerm m st
    let t1 ← now
    let d ← getT t
    let some o := d.op? | err "no behavioral rewrite can be done"
    if !(o.name == "_ == _" && (← o.isSys)) then err "no behavioral rewrite can be done"
    let ks ← subsOf d
    let left := ks[0]!
    let right := ks[1]!
    let n := (← modName m).str
    sep
    putLn s!"c-reduce in {n} : {format (← strT t) (15 + n.length)}"
    let so := (← getT left).sort
    if (← getS).cobasisUpdated && so.isHidden then
      let ops ← cobasisFor m so
      if !ops.isEmpty then
        putLn s!"using cobasis for {n}:"
        for o in ops do putLn s!"   {← (← getMod m).opStr o}"
        putLn "   ---------------------------------------"
      modS fun s => { s with cobasisUpdated := false }
    (flush : M Unit)
    let t2 ← now
    let trace := (← getS).trace
    let ok ← if ← recording then do
        -- the trace goes to the recorder as well, or only there
        let out := (← readThe Ctx).out
        let before ← out.modifyGet fun s => (s, "")
        let ok ← behavioralReduce m left right true
        let log ← out.modifyGet fun s => (s, before ++ if trace then s else "")
        modRec fun r => { r with log }
        pure ok
      else behavioralReduce m left right trace
    putLn s!"result: {ok}"
    putLn s!"c-rewrite time: {(← now) - t2}ms     parse time: {t1 - t0}ms"
  catch e =>
    if e.kind != .term then throw e
    sep
    putLn e.msg
    putLn s!"at line {(← lastTok).line}"

def showCommand : P Unit := do
  let t ← peek
  let noModule := "Warning: no module can be shown"
  if t.isKw "view" then
    discard next
    let n ← ident
    expect1 "."
    sep
    match lookupP (← getS).views n.image with
    | some v => putLn s!"\n{← viewStr v}"
    | none => putLn s!"Warning: no view with the name {n.image} is found"
  else if t.isKw "time" then
    discard next
    optDot
    let s ← getS
    let k ← now
    sep
    putLn s!"elapsed time {if s.timeChecked then "since the last time check" else "from the beginning"} : {k - s.time}ms"
    modS fun s => { s with time := k, timeChecked := true }
  else if t.isKw "rules" || (t.isId && (← peekN 2).isKw "rules") then
    let all := t.isId
    if all && t.image != "all" then err s!"expect \"all\"{atPos t}"
    if all then discard next
    discard next
    optDot
    sep
    let s ← getS
    match s.dyn, s.cur with
    | some m, _ => putLn s!"rules in the current module:\n\n{← showRules m all}"
    | none, some m => putLn s!"rules in {← modName m}:\n\n{← showRules m all}"
    | none, none => putLn noModule
  else if t.isKw "." then
    discard next
    sep
    let s ← getS
    match s.dyn <|> s.cur with
    | some m => putLn s!"\n{← moduleStr m}"
    | none => putLn noModule
  else if t.inKw ["cob", "cobasis"] then
    discard next
    let n ← if (← peek).isId then some <$> next else pure none
    expect1 "."
    let s ← getS
    let some m := s.dyn <|> s.cur | putLn noModule; return
    let d ← getMod m
    let here (t : Token) := s!"in the current module, at line {t.line}, column {t.endCol}."
    let so ← match n with
      | some t => do
        let l := d.sorts.filter fun x => x.isHidden && x.name == t.image
        if l.isEmpty then err s!"No hidden sort {t.image} {here t}"
        if l.size > 1 then err s!"Multiple hidden {t.image} {here t}"
        pure l[0]!
      | none => do
        let so := d.principal
        if !so.isHidden then err s!"No hidden {sortText so} {here (← lastTok)}"
        pure so
    fsep
    putLn s!"The cobasis for {d.sortStr so} is: "
    for o in ← cobasisFor m so do putLn s!"   {← d.opStr o}"
  else if startsModExpr t then
    let m ← modExpr none
    expect1 "."
    sep
    putLn s!"\n{← moduleStr m}"
  else syntaxErr t

def setCommand : P Unit := do
  let onOff : P Bool := return (← expect ["on", "off"]).image == "on"
  if ← accept "trace" then
    let b ← onOff
    modSt fun s => { s with trace := b }
    -- as in the original, `set cred trace off` ends the trace of `cred`
    if b then modS fun s => { s with trace := b }
  else if ← accept "cred" then
    expect1 "trace"
    let b ← onOff
    modS fun s => { s with trace := b }
  else if ← accept "print" then
    expect1 "with"
    expect1 "parens"
    let b ← onOff
    fsep
    putLn s!"ignore: set print with parens {if b then "on" else "off"}"
  else if ← accept "include" then
    let t ← ident
    if t.image != "BOOL" then err s!"expect BOOL{atPos t}"
    let b ← onOff
    modS fun s => { s with boolInclude := b }
    fsep
    if (← read).src.file then putLn s!"set include BOOL {if b then "on" else "off"}"
  else if ← accept "show" then
    let t ← ident
    let b ← onOff
    if t.image == "retract" then modSt fun s => { s with showRetract := b }
    else err s!"\"set show {t.image}\" is not supported"
    fsep
    if (← read).src.file then putLn s!"set show {t.image} {if b then "on" else "off"}"
  else err s!"this setting is not supported{atPos (← peek)}"
  optDot

def nameTok : P String := do
  let t ← next
  if t.kind == .eof then syntaxErr t
  return t.image

/-- Give a name to the last term: `call-that NAME .` -/
def callThat : P Unit := do
  let n ← nameTok
  expect1 "."
  let t ← lastTok
  let s ← getS
  let some x := s.term | err s!"no term is define for \"call-that\"{atPos t}"
  let some m := s.dyn | err s!"no module is open for \"call-that\"{atPos t}"
  located (do
    let o ← newOp n #[] (← getT x).sort none
    let e ← newEqn (← mk0 o) x
    addOp m o
    addEquation m e) (return atPos t)

def maskCommand : P Unit := do
  let mut first := true
  while first || (← peek).isId do
    first := false
    let t ← ident
    let some m := (← getS).dyn | err s!"no module is open{atPos t}"
    if t.image.startsWith "." then
      let n := t.image.drop 1
      let e ← match (← getMod m).eqs.find? (·.name == some n) with
        | some e => pure (some e)
        | none => (match parseInt? n with | some i => getRule m i.toNat | none => pure none : M _)
      let some e := e | err s!"no equation with name {n} at line {t.line}, column {t.endCol}."
      modMod m fun s => { s with mask := s.mask.push e }
    else if t.image == "all" then modMod m fun s => { s with mask := s.eqs }
    else err s!"expect an identifier starting with \".\" at line {t.line} column {t.col}."
  expect1 "."

/-! ## Applying equations by hand -/

/-- One selection, as a list from the inside to the outside. -/
partial def selection (at' : Bool) : P SelKind := do
  let t ← next
  if t.isKw "[" then
    let (_, b) ← intLit
    let mut e := b
    if (← peek).isId then
      let u ← next
      if u.image != ".." then err s!"expect \"..\"{atPos u}"
      let (v, n) ← intLit
      e := n
      if e < b then err s!"the range is empty{atPos v}"
    expect1 "]"
    return .range b e
  if t.isKw "(" then
    let mut l := []
    while (← peek).kind == .int do l := l ++ [(← intLit).2]
    expect1 ")"
    return .seq l
  if t.isId && t.image.startsWith "{" then
    -- the braces may be glued to the numbers
    let mut text := t.image
    while !text.endsWith "}" do
      let u ← next
      if u.kind == .eof || u.isKw "." then syntaxErr u
      text := text ++ u.image
    let mut l := []
    for w in ((text.drop 1).dropRight 1).splitOn "," do
      match parseInt? w.trim with
      | some n =>
        if n ≤ 0 then err s!"expect a positive number{atPos t}"
        l := l ++ [n.toNat - 1]
      | none => err s!"expect a natural number{atPos t}"
    return .sub l
  if t.isId && ["term", "top"].contains t.image then return if at' then .top else .within
  err s!"expect \"term\" or \"top\"  or a selection  at line {t.line}, column {t.col}."

/-- The equation named by `.NAME`, `-.NAME`, `MOD.NAME` or a number. -/
def ruleNamed (m : ModId) (t : Token) : P (Equation × Bool) := do
  let rev := t.image.startsWith "-"
  let n := if rev then t.image.drop 1 else t.image
  let n := match cut? n "." with | some (_, b) => b | none => n
  let s ← getMod m
  if let some e := (s.eqs ++ s.geqs).find? (·.name == some n) then return (e, rev)
  if let some i := parseInt? n then
    if let some e ← (getRule m i.toNat : M _) then return (e, rev)
  err s!"no equation with name {n} at line {t.line}, column {t.endCol}."

/-- `X = TERM, Y = TERM` -/
partial def bindings (m : ModId) : P (Array (String × TermId)) := do
  let mut r := #[]
  repeat
    let v ← ident
    let q ← ident
    if q.image != "=" then err s!"expect \"=\"{atPos q}"
    let mut st := ""
    if ← accept "(" then
      let mut depth := 1
      while depth > 0 do
        let u ← next
        if u.kind == .eof then syntaxErr u
        if u.isKw "(" then depth := depth + 1
        if u.isKw ")" then depth := depth - 1
        if depth > 0 then st := st ++ u.image ++ " "
    else st := (← identOrInt).image
    let t ← lastTok
    r := putP r v.image (← located (parseTerm m st) (return s!"{atLine t}\n"))
    if !(← accept ",") then break
  return r

def boolTrue (t : TermId) : P Bool := (topIs t keyTrue : M Bool)

def applyCommand : P Unit := do
  let t0 ← lastTok
  let some start := (← getS).term
    | err s!"no term is defined by \"start\" command,  at line {t0.line}, column {t0.endCol}."
  let m ← workModule
  let g ← Engine.new m
  let t ← next
  let isRed := t.inKw ["red", "reduction", "reduce"]
  let isPrint := t.isKw "print"
  if !(isRed || isPrint || t.isId || t.kind == .float) then syntaxErr t
  let binds ← if !isRed && !isPrint && (← accept "with") then bindings m else pure #[]
  let at' := (← expect ["at", "within"]).image == "at"
  let mut sel : Selection := [← selection at']
  while ← accept "of" do
    let outer ← selection at'
    -- `S of term` is just `S`
    if !(outer matches .top) then sel := outer :: sel
  let failed (e : Err) (sfx : String) : P Unit := do
    if e.kind == .quit || e.kind == .overflow then throw e
    err s!"{e.msg} at line {(← lastTok).line}{sfx}"
  let setTerm (t : TermId) : P Unit := modS fun s => { s with term := some t }
  if isPrint then
    sep
    putLn s!"apply print at {selStr sel}"
    try
      let r ← match ← g.select start sel with
        | some x => strT x.sel
        | none => strT start
      putLn s!"result: {format r 8}"
    catch e => failed e ".\n"
  else if isRed then
    sep
    putLn s!"apply red at {selStr sel}"
    try
      let r ← g.reduceAt start sel
      setTerm r
      let st := (← getS).stack
      if !st.isEmpty && (← boolTrue r) then
        putLn "result: true"
        putLn "condition is satisfied, applying rule"
        putLn "shifting focus back to previous context"
        let old := st.head!
        modS fun s => { s with term := some old, stack := st.tail }
        putLn s!"term: {← strT old}"
      else putLn s!"result: {← strT r}"
    catch e => failed e ".\n"
  else
    let (e, rev) ← ruleNamed m t
    let mut h : Subst := #[]
    let mut withs := #[]
    -- in the order of a Java hash map
    let slot (n : String) : Nat :=
      let h := n.foldl (fun (h : UInt32) c => 31 * h + c.val) 0
      ((h ^^^ (h >>> 16)) &&& 15).toNat
    for (n, x) in binds.qsort (fun a b => slot a.1 < slot b.1) do
      withs := withs.push s!"{n} = {← strT x}"
      let vs ← varsOf (if rev then e.left else e.right)
      let vs ← match e.cond with | some c => varsOf c vs | none => pure vs
      let some v := vs.find? (·.name == n)
        | err s!"no variable with name {n} in the equation at line {t.line}, column {t.endCol}."
      h := h.put v x
    sep
    putLn s!"{if rev then "reverse apply" else "apply"}: {format (← eqnStr e) 15}"
    putLn s!"term: {format (← strT start) 6}"
    if at' then putLn s!"at: {selStr sel}" else putLn "within term"
    if !withs.isEmpty then putLn s!"with: {", ".intercalate withs.toList}"
    try
      let r ← g.apply start e rev sel h
      setTerm r
      match (← getT r).cond with
      | some c =>
        modT r fun d => { d with cond := none }
        modS fun s => { s with stack := r :: s.stack, term := some c }
        putLn "shifting focus to condition"
        putLn s!"condition: {← strT c}"
      | none =>
        let st := (← getS).stack
        if !st.isEmpty && (← boolTrue r) then
          putLn "result: true"
          putLn "condition is satisfied, applying rule"
          putLn "shifting focus back to previous context"
          let old := st.head!
          modS fun s => { s with term := some old, stack := st.tail }
          putLn s!"term: {format (← strT old) 6}"
        else putLn s!"result: {format (← strT r) 8}"
    catch e => failed e ".\n"
  expect1 "."

def startCommand : P Unit := do
  let m ← workModule
  let st ← termOf m
  try
    let t0 ← now
    let t ← parseTerm m st
    modS fun s => { s with term := some t, stack := [] }
    sep
    putLn s!"start: {format (← strT t) 13}"
    putLn s!"parse time: {(← now) - t0}ms"
  catch e =>
    if e.kind != .term then throw e
    sep
    putLn e.msg
  expect1 "."

/-! ## The command loop -/

mutual
/-- Read one command. False if there is none, at the end of the source. -/
partial def command : P Bool := do
  modSt fun s => { s with depth := 0 }
  let t ← peek
  let take (x : P Unit) : P Bool := do discard next; x; return true
  if t.kind == .comment then return ← take (printComment t)
  if t.isId then
    match t.image with
    | "call-that" => return ← take callThat
    | "mask" => return ← take maskCommand
    | "umask" => return ← take do
      while (← peek).isId do discard next
      expect1 "."
      if let some m := (← getS).dyn then modMod m fun s => { s with mask := #[] }
    | "cases" => err s!"\"cases\" is not supported{atPos t}"
    | _ => return false
  if t.kind != .kw then return false
  match t.image with
  | "q" | "quit" =>
    putLn "Bye."
    (fail .quit "" : M Unit)
    return true
  | "in" | "input" => take inCommand
  | "pwd" => take do putLn (toString (← getS).dir)
  | "cd" => take do
    let n ← nameTok
    let d := (← getS).dir / n
    if ← (io d.isDir : M Bool) then modS fun s => { s with dir := d }
    else putLn s!"{n}: No such file or directory"
  | "ls" => take do
    let d := (← getS).dir
    let l ← (io d.readDir : M _)
    for x in (l.map (·.fileName)).qsort (· < ·) do putLn x
  | "show" | "sh" => take showCommand
  | "set" => take setCommand
  | "obj" | "object" => take (defineModule 0 "obj" ["endo", "end", "jbo"])
  | "dth" => take (defineModule 0 "dth" ["end", "endd"])
  | "th" | "theory" => take (defineModule 1 "th" ["endth", "end", "ht"])
  | "bth" => take (defineModule 2 "bth" ["endb", "end"])
  | "make" => take makeModule
  | "view" => take viewCommand
  | "open" => take (openCommand "open")
  | "openr" => take (openCommand "openr")
  | "close" => take closeCommand
  | "select" => take selectCommand
  | "parse" => take parseCommand
  | "red" | "reduce" => take reduceCommand
  | "cred" => take credCommand
  | "start" => take startCommand
  | "apply" => take applyCommand
  | "morph" | "cobasis" | "cob" | "use" =>
    err s!"\"{t.image}\" is not supported{atPos t}"
  | _ =>
    let decls := ["pr", "protecting", "ex", "extending", "us", "using", "inc", "including", "sort",
      "sorts", "dsort", "dsorts", "subsort", "subsorts", "var", "vars", "vars-of", "op", "ops",
      "op-as", "eq", "cq", "ceq", "[", "dfn", "define", "let", "mb"]
    if !decls.contains t.image then return false
    let s ← getS
    if s.dyn.isNone then
      let some m := s.cur | err "No module is open "
      fsep
      putLn s!"opening module {← modName m}."
      let c ← cloneMod m
      modS fun s => { s with dyn := some c }
    if t.inKw ["eq", "cq", "ceq", "["] then cleanCache
    let r ← modElt ((← getS).dyn.get!)
    modS fun s => { s with cobasisUpdated := true }
    return r

/-- `in FILE` -/
partial def inCommand : P Unit := do
  let n ← nameTok
  if !(← getS).files then err s!"\"in\" is not available here: there are no files to read"
  let dir := (← getS).dir
  let base := (dir / n).toString
  let isFile (p : String) : P Bool := (io (do
    return (← System.FilePath.pathExists p) && !(← System.FilePath.isDir p)) : M Bool)
  let path ← do
    if ← isFile base then pure base
    else if ← isFile (base ++ ".bob") then pure (base ++ ".bob")
    else if ← isFile (base ++ ".obj") then pure (base ++ ".obj")
    else err s!"can not find {n} in {dir}"
  let nested := (← read).src.file
  if nested then
    sep
    putLn s!"in {n}"
  cleanCache
  let bytes ← (io (IO.FS.readBinFile path) : M ByteArray)
  let text := match String.fromUTF8? bytes with
    | some s => s
    | none => String.mk (bytes.toList.map fun b => Char.ofNat b.toNat)
  let src ← (io (Src.new (text ++ "\n") true) : M Src)
  try
    withReader (fun c => { c with src }) batch
    if nested then
      sep
      putLn s!"exiting {path}"
  catch e =>
    if e.kind == .quit then throw e
    sep
    printErr e
  cleanCache
  modS fun s => { s with cobasisUpdated := true }

/-- All commands of a file. -/
partial def batch : P Unit := do
  repeat
    if ← accept "eof" then return
    if !(← command) then break
    (flush : M Unit)
  let t ← peek
  if t.kind != .eof then
    err s!"Unknown token {t.image} at line {t.line}, column {t.endCol}."

partial def printErr (e : Err) : P Unit := do
  if e.kind == .overflow then putLn e.msg
  else if e.msg.startsWith "multiple parsing results:" then putLn e.msg
  else if e.msg.startsWith "format:" then putLn (e.msg.drop 7)
  else if e.msg.isEmpty then putLn "BOBJ system error"
  else putLn (format e.msg)
end

/-- Commands from the keyboard or standard input, up to `q` or the end. -/
partial def repl (prompt : Bool) : P Unit := do
  let r := (← read).src
  repeat
    if prompt then
      put "BOBJ> "
      (flush : M Unit)
    try
      if !(← command) then
        let t ← peek
        if t.kind == .eof then return
        syntaxErr t
    catch e =>
      if e.kind == .quit then throw e
      printErr e
      -- forget the rest of the input that was read
      r.toks.set #[]
      r.cur.set 0
      let b ← r.buf.get
      let i ← r.pos.get
      let j := Id.run do
        let mut j := i
        while j < b.size && b[j]! != '\n' do j := j + 1
        return j
      r.pos.set j
    (flush : M Unit)

/-- Read files, then standard input. -/
def runAll (files : List String) (more : IO (Option String)) (prompt : Bool) : IO Unit := do
  let ctx ← Ctx.new
  let src ← Src.new "" false more
  let t ← IO.monoMsNow
  let se ← IO.mkRef { time := t, dir := ← IO.currentDir : Session }
  let go : P Unit := do
    initBuiltins
    for f in files do
      let one ← (io (Src.new s!"in {f}\n" false) : M Src)
      try discard <| withReader (fun c => { c with src := one }) command
      catch e =>
        if e.kind == .quit then throw e
        printErr e
      (flush : M Unit)
    repl prompt
  match ← ((go.run { src, se }).run ctx).toBaseIO with
  | .ok _ => pure ()
  | .error e => if !e.msg.isEmpty then IO.eprintln e.msg
  match ← (flush.run ctx).toBaseIO with
  | _ => pure ()

end Bobj
