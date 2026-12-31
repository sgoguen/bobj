import Bobj.Engine

/-! # Modules: equations, imports, renaming, printing -/

namespace Bobj

def modName (m : ModId) : M MName := return (← getMod m).name

/-! ## Adding equations -/

/-- Variables that can be replaced by the identity of the operation above. -/
partial def identityVars (s : ModData) (t : TermId) (acc : Array (Var × Op)) : M (Array (Var × Op)) := do
  let d ← getT t
  let .op o := d.head | return acc
  let ks ← subsOf d
  let mut acc := acc
  match (← getAttr o).identity with
  | some i =>
    for k in ks.extract 0 2 do
      let kd ← getT k
      match kd.head with
      | .var v =>
        if (kd.sort == i.res || s.lessSort i.res kd.sort) && !(acc.any (·.1 == v)) then
          acc := acc.push (v, i)
      | _ => acc ← identityVars s k acc
  | none => for k in ks do acc ← identityVars s k acc
  return acc

/-- Identity completion: add the instances of `e` for identity elements,
reduced, where they say something new. -/
def completeEquation (m : ModId) (e : Equation) : M Unit := do
  modSt fun x => { x with turnoff2Eq := true }
  let s ← getMod m
  let vars ← identityVars s e.left #[]
  if !vars.isEmpty then
    discard <| tryOpt do
      let known ← hasEqn s.eqs e
      let instantiate (l : List (Var × Op)) (keepOpen : Bool) : M (Option Equation) := do
        let inst (t : TermId) : M TermId := do
          let mut t := t
          for (v, i) in l do t ← substVar (some s) t v (← mkT s i #[])
          normalForm m t
        let a ← inst e.left
        let b ← inst e.right
        let c ← e.cond.mapM inst
        let v ← match c with | some c => boolValue c | none => pure 1
        if known || (← eqT a b) || (← isSubterm a b) then return none
        if v == 1 then return some { ← newEqn a b with home := e.home, line := e.line }
        if keepOpen then return some { ← newEqn a b c with home := e.home, line := e.line }
        return none
      let mut pool := #[]
      for x in vars do pool := pool ++ (← instantiate [x] true).toArray
      if vars.size == 2 then pool := pool ++ (← instantiate vars.toList false).toArray
      if vars.size == 3 then
        for l in [[0, 1], [0, 2], [1, 2], [0, 1, 2]] do
          pool := pool ++ (← instantiate (l.map fun i => vars[i]!) true).toArray
      for x in pool do
        if hasSub (← strT x.right) (← strT x.left) then continue
        if !(← hasEqn (← getMod m).eqs x) then
          modMod m fun s => { s with eqs := s.eqs.push { x with info := sysIntro } }
  modSt fun x => { x with turnoff2Eq := false }

def pushEqn (m : ModId) (e : Equation) : M Unit :=
  modMod m fun s => { s with eqs := s.eqs.push e }

def pushEqnNew (m : ModId) (e : Equation) : M Unit := do
  if !(← hasEqn (← getMod m).eqs e) then pushEqn m e

def pushGeneral (m : ModId) (e : Equation) : M Unit := do
  if !(← hasEqn (← getMod m).geqs e) then modMod m fun s => { s with geqs := s.geqs.push e }

def addEquation (m : ModId) (e : Equation) : M Unit := do
  completeEquation m e
  pushEqnNew m e

/-- Add an operation with the equations for idempotence and identity. -/
def addOpEqs (m : ModId) (o : Op) : M Unit := do
  addOp m o
  let s ← getMod m
  let a ← getAttr o
  let v ← newVar ("..." ++ o.res.name.toUpper) o.res
  if a.idem then
    let r ← tVar v
    discard <| tryOpt do pushEqn m (← newEqn (← mkT s o #[r, r]) r none sysDefault)
  if let some i := a.id then
    discard <| tryOpt do
      pushEqn m (← newEqn (← mkT s o #[← mkT s i #[], ← tVar v]) (← tVar v) none sysIntro)
      pushEqn m (← newEqn (← mkT s o #[← tVar v, ← mkT s i #[]]) (← tVar v) none sysIntro)

/-! ## Imports -/

def importModule (m src : ModId) : M Unit := do
  let x ← getMod src
  for so in x.sorts do addSort m so
  addSubsorts m x.subs
  for o in x.ops do if !(← getMod m).hasOp o then addOp m o
  for e in x.eqs do pushEqnNew m e
  for e in x.geqs do pushGeneral m e
  modMod m fun s =>
    let s := s.addModTokens x.name
    match x.qid with
    | some l => { s with qid := some (s.qid.getD #[] ++ l) }
    | none => s

def protectedImport (m src : ModId) : M Unit := do
  let n ← modName src
  modMod m fun s => { s with protects := s.protects.push n }
  importModule m src
def extendedImport (m src : ModId) : M Unit := do
  let n ← modName src
  modMod m fun s => { s with extends_ := s.extends_.push n }
  importModule m src
def usedImport (m src : ModId) : M Unit := do
  let n ← modName src
  modMod m fun s => { s with uses := s.uses.push n }
  importModule m src

/-! ## Copies with changed names -/

/-- A copy of `m` where sorts and operations are changed by `fs` and `fo`. -/
def mapModule (m : ModId) (name : MName) (fs : Srt → Srt) (fo : Op → M Op)
    (init : ModData → ModData := id) (complete : Bool := false)
    (subs : SubS → (Srt → Srt) → SubS := SubS.map) : M ModId := do
  let x ← getMod m
  let r ← newMod x.ty name
  modMod r init
  for so in x.sorts do addSort r (fs so)
  addSubsorts r (subs x.subs fs)
  for v in x.vars do addVar r (← v.reSort (fs v.sort))
  for o in x.ops do addOp r (← fo o)
  let s ← getMod r
  for e in x.eqs do
    let e ← e.mapM (mapT s fo fs)
    if complete then
      if !(← hasEqn (← getMod r).eqs e) then addEquation r e
    else pushEqnNew r e
  for e in x.geqs do pushGeneral r (← e.mapM (mapT s fo fs))
  modMod r fun s => { s with qid := x.qid.map (·.map fs) }
  return r

private def withParams (x : ModData) (s : ModData) : ModData :=
  { s with paraMods := x.paraMods, paraNames := x.paraNames, levels := x.levels }

def annotateModule (m : ModId) (n : String) (env : Env) : M ModId := do
  let x ← getMod m
  if x.name.isAnnot then return ← cloneMod m
  let r ← mapModule m (x.name.annotate n) (·.annotate n env) (·.annotate n env)
    (fun s => { withParams x s with protects := x.protects, bindings := x.bindings })
    (complete := true) (subs := SubS.mapAdd)
  modMod r fun s => { s with qid := none }
  return r

def changeModuleName (m : ModId) (a b name : MName) : M ModId := do
  let x ← getMod m
  mapModule m name (·.ch a b) (·.ch a b) fun s => { withParams x s with bindings := x.bindings }

def changeAbsModuleName (m : ModId) (a b name : MName) : M ModId := do
  let x ← getMod m
  mapModule m name (·.chAbs a b) (·.chAbs a b) fun s =>
    { s with paraMods := x.paraMods, paraNames := x.paraNames
             protects := x.protects.map (·.chAbs a b) }

def changeParameterName (m : ModId) (a b : String) : M ModId := do
  let x ← getMod m
  mapModule m x.name (·.chParam a b) (·.chParam a b) fun s =>
    { withParams x s with paraNames := x.paraNames.map fun n => if n == a then b else n }

/-- `changeSort`: rename one sort. -/
def changeSort (m : ModId) (name : MName) (a b : Srt) : M ModId := do
  let x ← getMod m
  if !x.hasSort a then return m
  let r ← mapModule m name (fun s => if s == a then b else s) (·.chSort a b)
    (withParams x) (subs := SubS.mapAdd)
  -- as in the original, all equations are listed again as general ones
  modMod r fun s => { s with geqs := s.eqs }
  return r

/-- `replaceOperation`: rename one operation. -/
def replaceOperation (m : ModId) (name : MName) (a b : Op) : M ModId := do
  let x ← getMod m
  if !x.hasOp a then return m
  let r ← newMod x.ty name
  modMod r (withParams x)
  for so in x.sorts do addSort r so
  addSubsorts r x.subs
  for v in x.vars do addVar r v
  for o in x.ops do
    if o == a then addOp r b
    else
      let n ← o.copy
      let f (i : Option Op) := i.map fun i => if i == a then b else i
      modAttr n fun t => { t with id := f t.id, implicitId := f t.implicitId }
      addOp r n
  for e in x.eqs do pushEqnNew r (← e.mapM (chOpT x a b))
  for e in x.geqs do pushGeneral r (← e.mapM (chOpT x a b))
  modMod r fun s => { s with qid := x.qid }
  return r

def ModData.hasAnnotation (s : ModData) (n : String) : Bool :=
  s.sorts.any (·.mod.hasNotation n) || s.ops.any (·.mod.hasNotation n)

def isParameterized (m : ModId) : M Bool := return !(← getMod m).paraNames.isEmpty

/-- The parameter `name :: module`. -/
def addParameter (m : ModId) (name : String) (p : ModId) (env : Env) : M Unit := do
  let s ← getMod m
  if s.paraNames.contains name then fail .mod s!"repeated module name {name}"
  if s.name == .atom name then
    fail .mod "parameter name can't be same as the module name"
  modMod m fun s => { s with paraNames := s.paraNames.push name, paraMods := s.paraMods.push p }
  if !(← isParameterized p) then
    importModule m (← annotateModule p name env)
  modMod m fun s => { s with params := s.sorts.size }

/-! ## Printing -/

def builtinNames : List String :=
  ["TRUTH-VALUE", "TRUTH", "IDENTICAL", "BOOL", "QID", "NZNAT", "NAT", "INT", "FLOAT"]

def isBuiltIn (m : ModId) : M Bool := do
  let s ← getMod m
  return s.sorts.all (·.sys) && (← s.ops.allM (·.isSys))
    && s.eqs.all (·.info == sysDefault) && s.geqs.all (·.info == sysDefault)
    && s.name.isAtom && builtinNames.contains s.name.str

def ModData.subsortStr (s : ModData) : List String :=
  s.subs.ents.toList.filterMap fun (p, v) =>
    if p.sys then
      let l := (v.filter (!·.sys)).toList
      if p.name == "Universal" || l.isEmpty then none
      else some s!"subsorts {" ".intercalate (l.map s.sortStr)}  < {s.sortStr p} ."
    else
      let l := v.filter fun x => !(v.any fun y => y != x && s.lessSort x y)
      if l.isEmpty then none
      else some s!"subsorts {" ".intercalate (l.map s.sortStr).toList} < {s.sortStr p} ."

def builtinText (n : String) : String :=
  match n with
  | "TRUTH-VALUE" => "dth TRUTH-VALUE is\n   sort Bool .\n   op true : -> Bool  .\n   op false : -> Bool .\nend\n"
  | "TRUTH" => "dth TRUTH is
   protecting TRUTH-VALUE .
   sort Universal .
   subsorts Bool < Universal
   vars X Y : Universal .
   var B : Bool .
   ops true false : -> Bool .
   op _ == _ : Universal Universal -> Bool .
   op _ =/= _ : Universal Universal -> Bool .
   op if _ then _ else _ fi : Bool Universal Universal -> Universal .
   eq X == X = true .
   eq if true then X else Y fi = X .
   eq if false then X else Y fi = Y .
   eq if B then X else X fi = X .
end
"
  | "BOOL" => "dth BOOL is
   protecting TRUTH .
   op _ and _ : Bool Bool -> Bool [assoc comm prec 20] .
   op _ or _ : Bool Bool -> Bool [assoc comm prec 30] .
   op _ xor _ : Bool Bool -> Bool [assoc comm ] .
   op _ implies _ : Bool Bool -> Bool  .
   op not _ : Bool -> Bool [prec 10] .
   eq not true = false .
   eq not false = true .
   eq true and B = B .
   eq false and B = false .
   eq true or B = true .
   eq false or B = B .
   eq B1 implies B2 = (not B1) or B2 .
end
"
  | "QID" => "dth QID is\n   protecting BOOL .\n   sort Id .\nend\n"
  | n => s!"dth {n} is\nend\n"

def moduleStr (m : ModId) : M String := do
  let s ← getMod m
  if ← isBuiltIn m then
    if ["TRUTH-VALUE", "TRUTH", "BOOL", "QID"].contains s.name.str then return builtinText s.name.str
  let all ← isBuiltIn m
  let mut r := (if s.ty == 1 then "th " else "dth ") ++ s.name.str
  if let some lv := s.levels then
    if !lv.isEmpty then
      let mut t := " [ "
      let mut l := 0
      for i in [0:s.paraNames.size] do
        while l < lv.size && i ≥ lv[l]! do l := l + 1
        if i > 0 then t := t ++ (if l > 0 && i == lv[l-1]! then " ] [ " else ", ")
        t := t ++ s!"{s.paraNames[i]!} :: {← modName s.paraMods[i]!}"
      r := r ++ t ++ " ]"
  r := r ++ " is \n"
  for (k, l) in [("protecting", s.protects), ("extending", s.extends_), ("including", s.uses)] do
    if !l.isEmpty then
      r := r ++ s!"   {k} {" ".intercalate (l.toList.map (·.str))} .\n"
  let own := s.sorts.filter fun x => all || !x.sys
  if own.size == 1 then r := r ++ s!"   sort {s.sortStr own[0]!}  .\n"
  else if own.size > 1 then
    r := r ++ s!"   sorts {" ".intercalate (own.map s.sortStr).toList}  .\n"
  for l in s.subsortStr do r := r ++ "   " ++ l ++ "\n"
  for x in own do
    let vs := s.varsOn x
    if !vs.isEmpty then
      r := r ++ (if vs.size == 1 then "   var " else "   vars ")
      for v in vs do r := r ++ v.name ++ " "
      r := r ++ s!": {s.sortStr x} .\n"
  -- constants with the same rank and attributes share a line
  let mut groups : Array (Op × Array Op) := #[]
  for o in s.consts do
    if !all && (← o.isSys) then continue
    let a ← getAttr o
    match ← groups.findIdxM? fun (k, _) => return k.res == o.res && (← getAttr k).prio == a.prio with
    | some i => groups := groups.modify i fun (k, l) => (k, l.push o)
    | none => groups := groups.push (o, #[o])
  for (k, l) in groups do
    r := r ++ (if l.size == 1 then "   op " else "   ops ")
    for o in l do r := r ++ (if o.name.contains ' ' then s!"({o.name}) " else o.name ++ " ")
    r := r ++ (← s.opStr k).drop (4 + k.name.length) ++ ".\n"
  for o in s.ops do
    if !o.isConst && (all || !(← o.isSys)) then r := r ++ "   " ++ (← s.opStr o) ++ ".\n"
  for e in s.eqs ++ s.geqs do
    if all || !(e.info == sysDefault || e.info == sysIntro) then
      r := r ++ "   " ++ (← eqnStr e) ++ " .\n"
  return r ++ "end\n"

/-- Equations in the order of their numbers: system equations come last. -/
def numberedRules (m : ModId) : M (Array Equation × Array Equation) := do
  let s ← getMod m
  if ← isBuiltIn m then return (s.eqs, #[])
  return (s.eqs.filter (·.info != sysDefault) ++ s.geqs.filter (·.info != sysDefault)
         , s.eqs.filter (·.info == sysDefault))

def getRule (m : ModId) (n : Nat) : M (Option Equation) := do
  let (a, b) ← numberedRules m
  return if n == 0 then none else (a ++ b)[n-1]?

def showRules (m : ModId) (all : Bool) : M String := do
  let (a, b) ← numberedRules m
  let l := if all then a ++ b else a
  let mut r := ""
  for i in [0:l.size] do
    let e := l[i]!
    r := r ++ (if e.name.isSome then "   " else s!"   [{i+1}] ") ++ (← eqnStr e) ++ "\n"
  return r

def opFullStr (o : Op) : M String := do
  let a ← getAttr o
  let srt (x : Srt) := x.name ++ "." ++ x.mod.str
  let mut r := "op " ++ o.name ++ " :"
  for x in o.args do r := r ++ " " ++ srt x
  r := r ++ s!" -> {srt o.res}  ["
  if a.assoc then r := r ++ " assoc"
  if a.comm then r := r ++ " comm"
  if a.idem then r := r ++ " idem"
  if let some i := a.id then r := r ++ s!" idr: {i.name}"
  if !a.behavioral then r := r ++ "ncong"
  if a.prio != 2147483647 then r := r ++ s!" prec {a.prio}"
  if let some g := a.gather then r := r ++ s!" gather({", ".intercalate g.toList})"
  if let some g := a.strategy then
    r := r ++ s!" strategy({", ".intercalate (g.toList.map toString)})"
  return if r.endsWith "[" then r.dropRight 1 else r ++ " ] "

end Bobj
