import Bobj.Term

/-! # Parsing terms with user-defined syntax

A chart parser over all segments of the token list, as in the Java class
`FastTermParser`.  Several readings may survive; `parseTerm` picks one by
priority, retracts, and overloading, or fails. -/

namespace Bobj

/-- Evaluate a module expression (for `term.(MODULE)`); in `Bobj.Commands`. -/
@[extern "bobj_module_expr_name"]
opaque moduleExprName (m : ModId) (s : String) : M MName

/-- `Float.parseFloat` accepts the token. -/
def isFloat (s : String) : Bool :=
  let s := if s.startsWith "-" || s.startsWith "+" then s.drop 1 else s
  if s == "NaN" || s == "Infinity" then true else
  let s := if (s.endsWith "f" || s.endsWith "F" || s.endsWith "d" || s.endsWith "D") then s.dropRight 1 else s
  let (m, e) := match s.splitOn "e" with
    | [m, e] => (m, some e)
    | _ => match s.splitOn "E" with
      | [m, e] => (m, some e)
      | _ => (s, none)
  let digits (x : String) := x.all Char.isDigit
  let expOk := match e with
    | none => true
    | some e =>
      let e := if e.startsWith "-" || e.startsWith "+" then e.drop 1 else e
      !e.isEmpty && digits e
  expOk && match m.splitOn "." with
    | [a] => !a.isEmpty && digits a
    | [a, b] => digits a && digits b && !(a.isEmpty && b.isEmpty)
    | _ => false

/-! ## Choosing between readings -/

partial def branches (t : TermId) : M (Array (Array Int)) := do
  let d ← getT t
  match d.head with
  | .var _ => return #[#[]]
  | .op o =>
    if o.isConst then return #[#[]]
    let p := (← getAttr o).prio
    let mut r := #[]
    for k in ← subsOf d do
      for b in ← branches k do r := r.push (b.push p)
    return r

private def lessPrio (a b : Array (Array Int)) : Bool := Id.run do
  if a.size != b.size then return false
  let mut less := false
  for i in [0:a.size] do
    let l := a[i]!
    let r := b[i]!
    for j in [0:min l.size r.size] do
      if l[j]! > r[j]! then return false
      if l[j]! < r[j]! then less := true
  return less

def checkRetract (l : Array TermId) : M (Array TermId) :=
  l.filterM fun t => return !(← needRetract t)

def checkPriority (l : Array TermId) : M (Array TermId) := do
  let ps ← l.mapM branches
  let mut r := #[]
  for i in [0:l.size] do
    let mut ok := true
    for j in [0:l.size] do
      if j != i && lessPrio ps[j]! ps[i]! then ok := false; break
    if ok then r := r.push l[i]!
  let mut out : Array TermId := #[]
  for t in r do
    let mut ok := true
    if let .op o := (← getT t).head then
      let p := (← getAttr o).prio
      for j in [0:out.size] do
        if let .op q := (← getT out[j]!).head then
          let p2 := (← getAttr q).prio
          if p < p2 then out := out.eraseIdxIfInBounds j; break
          else if p2 < p then ok := false; break
    if ok then out := out.push t
  return out

/-- `a` is `b` read with operations declared later, in the module itself. -/
partial def laterThan (s : ModData) (a b : TermId) : M Bool := do
  let da ← getT a
  let db ← getT b
  match da.head, db.head with
  | .var _, _ => return false
  | .op o, .var v => return o.res == v.sort
  | .op o, .op p =>
    if o.name != p.name || o.res != p.res || o.args != p.args then return false
    let x ← subsOf da
    let y ← subsOf db
    if s.name == o.mod && s.name != p.mod then
      for i in [0:x.size] do
        if !((← laterThan s x[i]! y[i]!) || (← eqT x[i]! y[i]!)) then return false
      return true
    else if o.mod == p.mod then
      let mut later := false
      for i in [0:x.size] do
        if ← laterThan s x[i]! y[i]! then later := true
        else if !(← eqT x[i]! y[i]!) then return false
      return later
    else return false

def checkOverloading (s : ModData) (l : Array TermId) : M (Array TermId) := do
  let mut r := #[]
  let mut best := l[0]!
  for t in l.extract 1 l.size do
    if ← laterThan s t best then best := t
    else if ← laterThan s best t then pure ()
    else r := r.push t; break
  return r.push best

/-! ## The chart -/

structure Parser where
  s : ModData
  id : ModId
  toks : Array String
  /-- nesting depth of brackets -/
  par : Array Int
  ops : Array Op

private def isOpen (all : Bool) (t : String) := t == "(" || (all && (t == "{" || t == "["))
private def isClose (all : Bool) (t : String) := t == ")" || (all && (t == "}" || t == "]"))

def Parser.new (id : ModId) (str : String) : M Parser := do
  let s ← getMod id
  let toks := tokenize str
  let mut par := #[]
  let mut n : Int := 0
  for t in toks do
    if isClose s.balanced t then n := n - 1
    par := par.push n
    if isOpen s.balanced t then n := n + 1
  let mut ops : Array Op := #[]
  for o in s.ops do
    let words := o.prod.filterMap fun | .str x => some x | _ => none
    if words.isEmpty then ops := ops.push o
    else if words.any toks.contains then
      match ops.findIdx? fun p => s.opLess o p with
      | some k => ops := (ops.extract 0 k).push o ++ ops.extract k ops.size
      | none => ops := ops.push o
  return { s, id, toks, par, ops }

private def headR (t : TermId) : M Bool := return (← getT t).headRetract

private def removable (s : ModData) (t x : TermId) : M Bool := do
  if ← eqS s t x then
    if ← needRetract x then return !(← needRetract t)
    if ← needRetract t then return false
    match (← getT t).head, (← getT x).head with
    | .op o, .op p => return s.opLess o p
    | _, _ => return false
  else if (← strT x) == (← strT t) then
    return (← needRetract x) && !(← needRetract t)
  else return false

private def dropFrom (s : ModData) (l : Array TermId) (t : TermId) (i : Nat) : M (Array TermId) := do
  let l := l.eraseIdxIfInBounds i
  let mut r := l.extract 0 i
  for x in l.extract i l.size do
    if !(← removable s t x) then r := r.push x
  return r.push t

/-- Add a reading unless an equal one is there; prefer readings without
retract at the top, and smaller operations. -/
def addReading (s : ModData) (l : Array TermId) (t : TermId) : M (Array TermId) := do
  for i in [0:l.size] do
    let x := l[i]!
    if ← eqS s t x then
      if ← headR x then
        if !(← headR t) then return ← dropFrom s l t i
        return l
      if !(← headR t) then
        if let (.op o, .op p) := ((← getT t).head, (← getT x).head) then
          if s.opLess o p then return ← dropFrom s l t i
      return l
    else if (← strT x) == (← strT t) then
      let hx ← headR x
      let ht ← headR t
      if hx && !ht then return ← dropFrom s l t i
      if !hx && ht then return l
  return l.push t

/-- Ways to match the pattern `prod[k:]` with the tokens `x … y`. -/
partial def Parser.tops (p : Parser) (prod : Array Tok) (k x : Nat) (y : Int) :
    Option (Array (List (Nat × Nat × Srt))) :=
  if k ≥ prod.size then if (x : Int) ≤ y then none else some #[]
  else if (x : Int) > y then none
  else match prod[k]! with
    | .str w => if w.trim == p.toks[x]! then p.tops prod (k+1) (x+1) y else none
    | .sort so => Id.run do
      let left := prod.size - k - 1
      let mut r := #[]
      let mut i := x
      while (i + left : Int) - 1 < y do
        if p.par[x]! == p.par[i]! then
          match p.tops prod (k+1) (i+1) y with
          | none => pure ()
          | some l =>
            let m := (x, i, so)
            if l.isEmpty then r := r.push [m]
            else for t in l do r := r.push (m :: t)
        i := i + 1
      return some r

private def cart : List (Array TermId) → Array (Array TermId)
  | [] => #[#[]]
  | l :: ls =>
    let r := cart ls
    l.flatMap fun x => r.map fun ys => #[x] ++ ys

private def shiftOk (x : M TermId) : M Bool := return (← tryOpt x).isSome

/-- Build the terms with operation `o` from readings of the arguments. -/
def Parser.join (p : Parser) (o : Op) (cands : List (Array TermId)) : M (Array TermId) := do
  let s := p.s
  let a ← getAttr o
  let mut out := #[]
  for ts in cart cands do
    let ds ← ts.mapM getT
    let mut ok := true
    if let some g := a.gather then
      for j in [0:ts.size] do
        if let .op q := ds[j]!.head then
          if !q.isConst && !ds[j]!.paren then
            let pr := (← getAttr q).prio
            if (g[j]! == "E" && a.prio < pr) || (g[j]! == "e" && a.prio ≤ pr) then ok := false; break
    if !ok then continue
    let some t ← tryOpt (mkT s o ts) | continue
    if o.key == keyMetaIf && a.info == sysDefault then
      if s.isSub ds[1]!.sort ds[2]!.sort then modT t fun d => { d with sort := ds[2]!.sort }
      if s.isSub ds[2]!.sort ds[1]!.sort then modT t fun d => { d with sort := ds[1]!.sort }
    -- drop readings that priorities would associate differently
    let n := ts.size
    let last := ds[n-1]!
    if let .op q := last.head then
      if a.prio < (← getAttr q).prio && o.endsHole && q.startsHole && !last.paren then
        let ks ← subsOf last
        if ← shiftOk (do
            let b ← mkT s o (ts.set! (n-1) ks[0]!)
            mkT s q (ks.set! 0 b)) then continue
    let first := ds[0]!
    if let .op q := first.head then
      if a.prio < (← getAttr q).prio && o.startsHole && q.endsHole && !first.paren then
        let ks ← subsOf first
        if ← shiftOk (do
            let b ← mkT s o (ts.set! 0 ks.back!)
            mkT s q (ks.set! (ks.size-1) b)) then continue
    out := out.push t
  return out

/-- Copies of the readings in a cell that could have the sort `so`. -/
def Parser.select (p : Parser) (cell : Array TermId) (so : Srt) : M (Array TermId) := do
  let s := p.s
  let mut r := #[]
  for t in cell do
    let d ← getT t
    let c ← copyT (some s) t
    modT c fun e => { e with paren := d.paren }
    let cs := (← getT c).sort
    if s.isSub cs so || s.isSub so cs || s.commonSuper cs so || (s.canApply so cs).isSome then
      r := r.push c
  return r

/-- Readings qualified by a sort or module: `term . NAME`. -/
def Parser.qualified (p : Parser) (dest cell : Array TermId) (mn : MName) : M (Array TermId) := do
  let s := p.s
  let mut dest := dest
  for t in cell do
    let d ← getT t
    let .op o := d.head | continue
    if let .atom a _ := mn.node then
      if let some so := s.sorts.find? (·.name == a) then
        if s.isSub o.res so then dest := dest.push t
    let isParam := match mn.atomStr? with | some a => s.paraNames.contains a | none => false
    let om := o.mod
    if o.mod?.isSome && om == mn && !(← dest.anyM (eqT · t)) then dest := dest.push t
    else if isParam && om.isAnnot && om.atomStr? == mn.atomStr? then
      if !d.isComposite || d.paren then dest ← addReading s dest t
    else if isParam && om.isAtom && o.res.isInitial then
      if let some i := s.paraNames.findIdx? (some · == mn.atomStr?) then
        if (← getMod s.paraMods[i]!).hasSort o.res && (!d.isComposite || d.paren) then
          dest ← addReading s dest t
    else
      let mut l : Array Op := #[]
      for x in s.opsNamed o.name do
        if x.mod == mn && s.opLess o x then
          if !(l.any fun y => s.opLess y x) then l := l.push x
      for x in l do
        if let some t ← tryOpt (mkShared (some s) x d.subs) then dest := dest.push t
  return dest

partial def Parser.run (p : Parser) : M (Array TermId) := do
  let s := p.s
  let n := p.toks.size
  if n == 0 then return #[]
  let hasNat := s.sysSortNamed "NzNat" "NZNAT"
  let hasInt := s.sysSortNamed "Int" "INT"
  let hasFloat := s.sysSortNamed "Float" "FLOAT"
  let hasQid := s.hasSysSort idSort
  let mut tab : Array (Array TermId) := Array.replicate (n * n) #[]
  for len in [0:n] do
    for i in [0:n-len] do
      let e := i + len
      if p.par[i]! != p.par[e]! then continue
      if Id.run (do
          for j in [i+1:e+1] do if p.par[j]! < p.par[i]! then return true
          return false) then continue
      let first := p.toks[i]!
      let lastT := p.toks[e]!
      let numeric (t : String) := (parseInt? t).isSome || isFloat t
      if !(s.firsts.contains first || first.startsWith "'" || first.startsWith "r:"
          || first.startsWith "~setsort~" || first.startsWith "~sort~"
          || first.startsWith "~sort*~" || numeric first) then continue
      if !(s.lasts.contains lastT || lastT.startsWith "'"
          || (len > 0 && p.toks[e-1]! == ".") || numeric lastT) then continue
      let at_ (a b : Nat) := a * n + b
      let mut cell : Array TermId := #[]
      if len == 0 then
        if let some v := s.vars.find? (·.name == first) then
          cell ← addReading s cell (← tVar v)
      if len > 1 && first == "(" && lastT == ")" then
        for t in tab[at_ (i+1) (e-1)]! do
          modT t fun d => { d with paren := true }
          cell ← addReading s cell t
      if len == 0 then
        let const (so : Srt) : M TermId := do mk0 (← newOp first #[] so (some so.mod))
        if let some k := parseInt? first then
          if hasNat && k > 0 then
            cell ← addReading s cell (← const (.new "NzNat" (.atom "NZNAT")))
          if hasInt && k < 0 then
            cell ← addReading s cell (← const (.new "Int" (.atom "INT")))
        if hasFloat && isFloat first then
          cell ← addReading s cell (← const (.new "Float" (.atom "FLOAT") .plain sysDefault))
        if first.startsWith "'" then
          for so in s.qid.getD #[] do cell ← addReading s cell (← const so)
      for o in p.ops do
        match p.tops o.prod 0 i e with
        | none => pure ()
        | some ms =>
          if ms.isEmpty then
            if o.isConst then cell ← addReading s cell (← mk0 o)
          else for m in ms do
            let c ← m.mapM fun (x, y, so) => p.select tab[at_ x y]! so
            for t in ← p.join o c do cell ← addReading s cell t
            if cell.size > 1 then
              let l ← checkRetract cell
              if l.size > 1 then
                let ll ← checkPriority l
                cell := if ll.isEmpty then l else ll
              else if l.size == 1 then cell := l
      if len > 1 && p.toks[e-1]! == "." then
        cell ← p.qualified cell tab[at_ i (e-2)]! (.atom lastT)
      if len > 3 && first != "(" && lastT == ")" then
        -- `term . ( module expression )`
        let mut pos := e
        let mut cnt := 1
        while cnt > 0 && pos > i do
          pos := pos - 1
          if p.toks[pos]! == "(" then cnt := cnt - 1
          else if p.toks[pos]! == ")" then cnt := cnt + 1
        if cnt == 0 && pos ≥ i + 2 && p.toks[pos-1]! == "." then
          let me := " ".intercalate (p.toks.extract (pos+1) e).toList
          if let some mn ← tryOpt (moduleExprName p.id me) then
            cell ← p.qualified cell tab[at_ i (pos-2)]! mn
      if len > 2 && first.startsWith "r:" then
        if let some (sup, sub) := cut? (first.drop 2) ">" then
          let a := s.sortNamed sup.trim
          let b := s.sortNamed sub.trim
          if a.size == 1 && b.size == 1 && s.subs.isSub a[0]! b[0]! then
            for t in tab[at_ (i+1) e]! do
              let d ← getT t
              if d.paren && s.isSub d.sort a[0]! then
                let r ← tryOpt do
                  let o ← newOp s!"r:{a[0]!.name}>{b[0]!.name}(_)" #[a[0]!] b[0]! (some mBOBJ)
                  modAttr o fun x => { x with info := "system-retract" }
                  mkT s o #[t]
                if let some r := r then cell := cell.push r
      if len > 4 && first == "~setsort~" && p.toks[i+1]! == "(" && lastT == ")" && p.toks[i+3]! == "," then
        for so in s.sortNamed p.toks[i+2]! do
          for t in tab[at_ (i+4) (e-1)]! do
            let r ← tryOpt do
              let c ← mk0 (← newOp so.name #[] univSort (some mBOBJ))
              mkT s (← setsortOp) #[c, t]
            if let some r := r then cell := cell.push r
      if len > 2 && (first == "~sort~" || first == "~sort*~") && p.toks[i+1]! == "(" && lastT == ")" && hasQid then
        for t in tab[at_ (i+2) (e-1)]! do
          let r ← tryOpt do
            mkT s (← if first == "~sort~" then sortOp else finalSortOp) #[t]
          if let some r := r then cell := cell.push r
      tab := tab.set! (at_ i e) cell
  return tab[n-1]!

def Parser.unknown (p : Parser) : String :=
  ", ".intercalate (p.toks.filter fun t =>
    !p.s.tokens.contains t && t != "," && t != "(" && t != ")").toList

private def ambiguous (s : ModData) (l : Array TermId) (sep : Bool) : M TermId := do
  let line := "------------------------------------------"
  let a ← structT s l[0]! false
  let b ← structT s l[1]! false
  let (a, b) ← if a == b then pure (← structT s l[0]! true, ← structT s l[1]! true) else pure (a, b)
  let _ := sep
  throw { kind := .term, count := l.size
          msg := s!"multiple parsing results:\n{line}\n{a}{line}\n{b}{line}" }

private def choose (s : ModData) (l : Array TermId) : M (Option TermId) := do
  let l ← checkPriority l
  if l.size == 1 then return l[0]!
  let r ← checkRetract l
  if r.size == 1 then return r[0]!
  let r ← l.filterM (hasOpT · keyMetaIf)
  if r.size == 1 then return r[0]!
  let r ← checkOverloading s l
  if r.size == 1 then return r[0]!
  discard <| ambiguous s l true
  return none

def parseTerm (m : ModId) (st : String) : M TermId := do
  let p ← Parser.new m st
  let l ← p.run
  if l.isEmpty then
    let u := p.unknown
    if !u.isEmpty then
      fail .term (format s!"Errors at the following token(s): {u}, when parsing \"{st.trim}\" ")
    fail .term (format s!"No parse for {st.trim}")
  if l.size == 1 then return l[0]!
  return (← choose p.s l).getD l[0]!

/-- Parse a term whose sort has to be related to `expect`. -/
def parseTermAs (m : ModId) (st : String) (expect : Srt) : M TermId := do
  let p ← Parser.new m st
  let s := p.s
  let all ← p.run
  let l ← all.filterM fun t => do
    let x := (← getT t).sort
    return s.lessSort x expect || s.lessSort expect x || s.commonSub expect x || s.commonSuper expect x
  if l.isEmpty then
    if all.size == 1 then fail .term s!"{st}is not on the sort {expect.name}"
    let u := p.unknown
    if !u.isEmpty then
      fail .term (format s!"Errors at the following token(s): \"{u}\", when parsing \"{st.trim}\" ")
    fail .term (format s!"No parse for {st.trim} ")
  if l.size == 1 then return l[0]!
  return (← choose s l).getD l[0]!

end Bobj
