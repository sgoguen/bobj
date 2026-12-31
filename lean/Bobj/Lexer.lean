import Bobj.Cred

/-! # Tokens

The token manager of the JavaCC grammar: the longest match wins, and among
matches of the same length the one listed first. Tokens are read on demand. -/

namespace Bobj

inductive TK | kw | ident | int | float | comment | other | eof
  deriving BEq, Inhabited

structure Token where
  kind : TK
  image : String
  line : Nat
  col : Nat
  endLine : Nat
  endCol : Nat
  /-- positions of the first character and after the last one -/
  start : Nat := 0
  stop : Nat := 0
  deriving Inhabited

/-- A source of commands, with the tokens that were read ahead. -/
structure Src where
  buf : IO.Ref (Array Char)
  pos : IO.Ref Nat
  line : IO.Ref Nat
  /-- column of the last character read -/
  col : IO.Ref Nat
  /-- more text, for the keyboard -/
  more : IO (Option String)
  toks : IO.Ref (Array Token)
  cur : IO.Ref Nat
  /-- reading from a file rather than the keyboard -/
  file : Bool

def Src.new (text : String) (file : Bool) (more : IO (Option String) := pure none) : IO Src :=
  return { buf := ← IO.mkRef text.toList.toArray, pos := ← IO.mkRef 0, line := ← IO.mkRef 1
           col := ← IO.mkRef 0, more, toks := ← IO.mkRef #[], cur := ← IO.mkRef 0, file }

def keywords : List String :=
  ["obj", "th", "bth", "dth", "endo", "endth", "endb", "endd", "end", "pr", "protecting", "ex",
   "extending", "us", "use", "using", "inc", "including", "is", "sort", "sorts", "dsort", "dsorts",
   "psort", "subsort", "subsorts", "var", "vars", "op", "ops", "op-as", "eq", "cq", "ceq", "assoc",
   "comm", "idem", "prec", "idr:", "id:", "ncong", "memo", "<", "->", ".", "vars-of", ":", "::",
   "+", "||", "to", "*", "[", "]", "dfn", "red", "cred", "solve", "open", "openr", "close", "view",
   "endv", "from", "load", "apply", "start", "at", "with", "within", "print", "parens", "of", "q",
   "pwd", "cd", "ls", "in", "show", "make", "endm", "let", "***>", "cobasis", "cob", "cov", "eof",
   "select", "set", "trace", "on", "off", "full", "parse", "include", "reduction", "reduce", "time",
   "rules", "jbo", "associative", "commutative", "ht", "weiv", "endview", "gathering", "precedence",
   "theory", "sh", "quit", "idempotent", "object", "identity", "define", "input", "context", "case",
   "for", "morph", "mb", "(", ")", ","]

private def kwSet : Std.HashMap String Unit := keywords.foldl (fun h k => h.insert k ()) {}

private def inR (c : Char) (l : List (Nat × Nat)) : Bool :=
  l.any fun (a, b) => a ≤ c.toNat && c.toNat ≤ b

private def idChar (c : Char) : Bool :=
  c.isAlphanum || "$_-'+*<>?|=&/^%#!@~;{}\\\"".contains c ||
  inR c [(0xc0, 0xd6), (0xd8, 0xf6), (0xf8, 0x1fff), (0x3040, 0x318f), (0x3300, 0x337f),
         (0x3400, 0x3d2d), (0x4e00, 0x9fff), (0xf900, 0xfaff)]

private def blankOrOpen (c : Char) : Bool := " \n\t\r(".contains c

/-- End of the longest identifier from `i`, or `i`. -/
private partial def identEnd (b : Array Char) (i : Nat) : Nat := Id.run do
  let mut reach := #[i]
  let mut best := i
  let mut k := 0
  while k < reach.size do
    let j := reach[k]!
    k := k + 1
    best := max best j
    let some c := b[j]? | continue
    let add (r : Array Nat) (n : Nat) := if r.contains n then r else r.push n
    if idChar c then reach := add reach (j + 1)
    if let some d := b[j+1]? then
      if ((c == ':' || c == '.') && !blankOrOpen d) || (!blankOrOpen c && c != ')' && d == ':') then
        reach := add reach (j + 2)
    -- only the last few positions matter
    if k > 64 then
      reach := reach.extract k reach.size
      k := 0
  return best

private partial def skip (b : Array Char) (i : Nat) (p : Char → Bool) : Nat :=
  match b[i]? with
  | some c => if p c then skip b (i + 1) p else i
  | none => i

private def expEnd (b : Array Char) (i : Nat) : Nat := Id.run do
  let some c := b[i]? | return i
  if c != 'e' && c != 'E' then return i
  let j := match b[i+1]? with | some '+' | some '-' => i + 2 | _ => i + 1
  let k := skip b j (·.isDigit)
  return if k > j then k else i

private def suffix (b : Array Char) (i : Nat) (s : String) : Nat :=
  match b[i]? with | some c => if s.contains c then i + 1 else i | none => i

private def intEnd (b : Array Char) (i : Nat) : Nat := Id.run do
  let some c := b[i]? | return i
  if !c.isDigit then return i
  let isHex (c : Char) := c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
  if c == '0' then
    if b[i+1]? == some 'x' || b[i+1]? == some 'X' then
      let j := skip b (i + 2) isHex
      if j > i + 2 then return suffix b j "lL"
    return suffix b (skip b (i + 1) fun c => '0' ≤ c && c ≤ '7') "lL"
  return suffix b (skip b i (·.isDigit)) "lL"

private def floatEnd (b : Array Char) (i : Nat) : Nat := Id.run do
  let j := skip b i (·.isDigit)
  if b[j]? == some '.' then
    let k := skip b (j + 1) (·.isDigit)
    if j == i && k == j + 1 then return i
    return suffix b (expEnd b k) "fFdD"
  if j == i then return i
  let k := expEnd b j
  let l := suffix b k "fFdD"
  return if l > j then l else i

/-- End of a string or character literal. -/
private partial def quoteEnd (b : Array Char) (i : Nat) (q : Char) (one : Bool) : Nat := Id.run do
  if b[i]? != some q then return i
  let mut j := i + 1
  let mut n := 0
  while j < b.size do
    let c := b[j]!
    if c == q then return if one && n != 1 then i else j + 1
    if c == '\n' || c == '\r' then return i
    if c == '\\' then
      let some d := b[j+1]? | return i
      if "ntbrf\\'\"".contains d then j := j + 2
      else if '0' ≤ d && d ≤ '7' then
        j := min (skip b (j + 1) fun c => '0' ≤ c && c ≤ '7') (j + 4)
      else return i
    else j := j + 1
    n := n + 1
  return i

/-- Move over one character, keeping line and column as JavaCC does. -/
private def advance (r : Src) (n : Nat) : IO Unit := do
  let b ← r.buf.get
  for _ in [0:n] do
    let i ← r.pos.modifyGet fun i => (i, i + 1)
    let nl := i > 0 && b[i-1]? == some '\n'
    if nl then
      r.line.modify (· + 1)
      r.col.set 0
    let c := b[i]!
    if c == '\t' then r.col.modify fun k => k + (8 - k % 8)
    else r.col.modify (· + 1)

private partial def readMore (r : Src) : IO Bool := do
  match ← r.more with
  | some s =>
    r.buf.modify (· ++ s.toList.toArray)
    return true
  | none => return false

/-- Read the next token. -/
partial def Src.lex (r : Src) : M Token := do
  let b ← r.buf.get
  let i ← r.pos.get
  match b[i]? with
  | none =>
    if ← io (readMore r) then r.lex
    else
      let l ← r.line.get
      let c ← r.col.get
      return { kind := .eof, image := "", line := l, col := c, endLine := l, endCol := c, start := i, stop := i }
  | some c =>
    if isSp c || c == '\x0c' then
      io (advance r 1)
      return ← r.lex
    let star (n : Nat) := (List.range n).all fun k => b[i+k]? == some '*'
    let id := identEnd b i
    if star 3 && b[i+3]? == some '(' && id ≤ i + 4 then
      -- a comment up to `)***`
      let mut j := i + 4
      while j < b.size && !(b[j]? == some ')' && b[j+1]? == some '*' && b[j+2]? == some '*'
          && b[j+3]? == some '*') do j := j + 1
      if j ≥ b.size then
        if ← io (readMore r) then return ← r.lex
        io (advance r (b.size - i))
        fail .parse s!"Lexical error at line {← r.line.get}, column {← r.col.get}.  Encountered: <EOF> after : \"\""
      io (advance r (j + 4 - i))
      return ← r.lex
    if star 3 && id ≤ i + 3 then
      -- a comment up to the end of the line
      io (advance r (skip b i (fun c => c != '\n' && c != '\r') - i))
      return ← r.lex
    let word := String.mk (b.extract i (max id (i + 1))).toList
    -- symbols that are no identifiers: parentheses, commas, brackets, colons, periods
    let sym := if id > i then id else i + 1
    let (kind, stop) := Id.run do
      let mut best := (TK.other, i)
      if kwSet.contains word then best := (.kw, sym)
      for (k, e) in [(TK.int, intEnd b i), (.float, floatEnd b i), (.other, quoteEnd b i '\'' true),
                     (.other, quoteEnd b i '"' false), (.ident, id)] do
        if e > best.2 then best := (k, e)
      return best
    if stop == i then
      io (advance r 1)
      fail .parse s!"Lexical error at line {← r.line.get}, column {← r.col.get}.  Encountered: \"{c}\" ({c.toNat}), after : \"\""
    io (advance r 1)
    let line ← r.line.get
    let col ← r.col.get
    io (advance r (stop - i - 1))
    let image := String.mk (b.extract i stop).toList
    let t := { kind, image, line, col, endLine := ← r.line.get, endCol := ← r.col.get, start := i, stop : Token }
    if image == "***>" then
      -- the comment to print goes up to the end of the line
      let j := skip b stop (· != '\n')
      io (advance r (min (j + 1) b.size - stop))
      return { t with kind := .comment, image := String.mk (b.extract stop j).toList, stop := j }
    return t

end Bobj
