import Bobj.Builtin

/-! # Behavioral reduction: circular coinductive rewriting -/

namespace Bobj

/-- Counters for the names of generated variables. -/
abbrev VarList := Array (String × Nat)

/-- `op` applied to fresh variables. -/
def createTerm (o : Op) (vl : VarList) : M (TermId × VarList) := do
  let mut vl := vl
  let mut args := #[]
  for s in o.args do
    let k := (lookupP vl s.name).getD 0 + 1
    vl := putP vl s.name k
    args := args.push (← tVar (← newVar s!"~sysvar~{s.name}-{k}" s))
  return (← mk0 o args, vl)

/-- Equations `f(x) = x` on hidden sorts give the shape of the elements. -/
def hiddenShapes (s : ModData) : M (Array (Srt × Equation)) := do
  let mut r := #[]
  for e in s.eqs do
    let l ← getT e.left
    let x ← getT e.right
    if l.sort.isHidden && x.sort.isHidden && e.cond.isNone then
      if let .var v := x.head then
        if (← varsOf e.left) == #[v] then r := putP r l.sort e
  return r

/-- Quiet reduction to normal form. -/
def quietNf (m : ModId) (t : TermId) : M TermId := do
  let old := (← getSt).trace
  modSt fun s => { s with trace := false }
  let r ← normalForm m t
  modSt fun s => { s with trace := old }
  return r

/-- Collect the methods of a term; false when an operation is not congruent. -/
partial def collectMethods (t : TermId) (r : IO.Ref (Array Op)) : M Bool := do
  let d ← getT t
  let .op o := d.head | return true
  if !(← getAttr o).behavioral then return false
  if ← o.isMethod then
    if !(← r.get).contains o then r.modify (·.push o)
  for k in ← subsOf d do
    if !(← collectMethods k r) then return false
  return true

partial def judgeIn (t : TermId) (c : Array Op) : M Bool := do
  let d ← getT t
  let .op o := d.head | return true
  if !(c.contains o || (← o.isSys) || o.name == "eq") then return false
  (← subsOf d).allM (judgeIn · c)

partial def judge (t : TermId) (c : Array Op) : M Bool := do
  let d ← getT t
  let .op o := d.head | return true
  if !(← getAttr o).behavioral then return false
  if c.contains o then (← subsOf d).allM (judgeIn · c)
  else (← subsOf d).allM (judge · c)

partial def isDirectObservation (t : TermId) : M Bool := do
  let d ← getT t
  let .op o := d.head | return true
  if !(← getAttr o).behavioral then return false
  let ks ← subsOf d
  if ← ks.anyM fun k => return match (← getT k).head with | .var v => v.sort.isHidden | _ => false then
    return !o.res.isHidden
  ks.allM isDirectObservation

/-- The operations above hidden arguments; none when one is not in `list`. -/
partial def dependents (t : TermId) (list : Array Op) (acc : Array Op) : M (Option (Array Op)) := do
  let d ← getT t
  let .op o := d.head | return some acc
  let mut acc := acc
  let mut found := false
  for k in ← subsOf d do
    let some a ← dependents k list acc | return none
    acc := a
    if (← getT k).sort.isHidden then
      found := true
      break
  if found || o.res.isHidden then
    if !list.contains o then return none
    if !acc.contains o then acc := acc.push o
  return some acc

def isFlat (t : TermId) : M Bool := do
  (← kids t).allM fun k => return !(← getT k).sort.isHidden || (← getT k).isVar

partial def preserves (t : TermId) (key : Op) (cols cobasis : Array Op) : M Bool := do
  let d ← getT t
  let .op o := d.head | return true
  let hidden ← (← subsOf d).filterM fun k => return (← getT k).sort.isHidden
  if o == key then
    hidden.allM fun k => do
      match (← getT k).head with
      | .var _ => return true
      | .op p => return (← isFlat k) && cobasis.contains p
  else if cols.contains o then hidden.allM (preserves · key cols cobasis)
  else return false

/-- `mth(x..)`, with the shape of hidden elements put in. -/
private def methodTerm (s : ModData) (o : Op) (shapes : Array (Srt × Equation)) :
    M (TermId × TermId × VarList) := do
  let (orig, vl) ← createTerm o #[]
  let mut t := orig
  for k in [0:o.arity] do
    if let some e := lookupP shapes o.args[k]! then
      let some x := (← getT (← kids t)[k]!).var? | continue
      let some v := (← getT e.right).var? | continue
      t ← substVar (some s) t x (← substVar (some s) e.left v (← kids t)[k]!)
  return (orig, t, vl)

/-- `o` applied to fresh variables, but to `t` at argument `k`. -/
private def around (s : ModData) (o : Op) (vl : VarList) (k : Nat) (t : TermId) : M TermId := do
  let (a, _) ← createTerm o vl
  let some x := (← getT (← kids a)[k]!).var? | return a
  substVar (some s) a x t

/-- The cobasis of a module. With `valid`, also find the operations below
which coinduction hypotheses can be used. -/
def getCobasis (m : ModId) (valid : Option (IO.Ref (Array Op)) := none) : M (Array Op) := do
  let s ← getMod m
  let atts ← s.ops.filterM (·.isAttribute)
  let mths ← s.ops.filterM (·.isMethod)
  let shapes ← hiddenShapes s
  let cb ← IO.mkRef (#[] : Array Op)
  let mut cols : Array Op := #[]
  let mut depend : Array (Op × Array Op) := #[]
  let mut terms : Array (Op × Array TermId) := #[]
  for mo in mths do
    let (orig, mt, vl) ← methodTerm s mo shapes
    let so := (← getT mt).sort
    for a in atts do
      if a.isConst || (← a.isSys) then continue
      for k in [0:a.arity] do
        if !s.isSub so a.args[k]! then continue
        if valid.isNone && orig != mt then
          if ← collectMethods (← quietNf m (← around s a vl k orig)) cb then continue
        let t ← quietNf m (← around s a vl k mt)
        if !(← collectMethods t cb) && !(← cb.get).contains mo then cb.modify (·.push mo)
        else if ← isDirectObservation t then cols := cols.push mo
  let mut j := 0
  while j < (← cb.get).size do
    let c := (← cb.get)[j]!
    j := j + 1
    if c.isConst then continue
    for mo in mths do
      if (← cb.get).contains mo then continue
      let (_, mt, vl) ← methodTerm s mo shapes
      for k in [0:c.arity] do
        if !s.isSub (← getT mt).sort c.args[k]! then continue
        let t ← (if valid.isNone then normalForm m else quietNf m) (← around s c vl k mt)
        if !(← judge t (← cb.get)) then cb.modify (·.push mo)
        else if let some v := valid then
          if !(← v.get).contains mo then
            v.modify (·.push mo)
            match ← dependents t cols #[] with
            | some ops => depend := putP depend mo ops
            | none => terms := putP terms mo (((lookupP terms mo).getD #[]).push t)
  for a in atts do
    if !(← a.isSys) && a.args.any (·.isHidden) then cb.modify (·.insertIdx! 0 a)
  let result ← cb.get
  if let some v := valid then
    let mut done : Array Op := #[]
    repeat
      let some (k, _) := depend.find? fun (_, ops) => ops.all done.contains | break
      done := done.push k
      depend := depend.filter (·.1 != k)
    let mut pres := #[]
    for (k, ts) in terms do
      if done.contains k then continue
      if ← ts.allM (preserves · k done result) then pres := pres.push k
    v.set (done ++ pres)
  return result

def cobasisFor (m : ModId) (so : Srt) : M (Array Op) := do
  let s ← getMod m
  return (← getCobasis m).filter fun o => o.args.any (s.isSub so ·)

/-- A pair of terms to be proved equal. -/
structure Goal where
  sort : Srt
  left : TermId
  right : TermId
  oldLeft : TermId
  oldRight : TermId
  vars : VarList
  deriving Inhabited

/-- Normal form with the equations of the module and, at the top and below
the operations `valid`, with the assumed equations. -/
partial def coindNf (g : Engine) (m : ModId) (s : ModData) (t : TermId) (assume : Array Equation)
    (valid : Array Op) : M TermId := do
  modT t fun d => { d with changed := false }
  let mut used := ((← getT t).usedeq).getD #[]
  let mut flag := false
  let mut result ← normalForm m t
  let mut target : Option TermId := none
  for i in [0:assume.size] do
    let e := assume[i]!
    if let some h ← g.getMatch result e.left then
      let mut x ← substT s h e.right
      flag := true
      used := used.push s!"C{i+1}"
      let d ← getT x
      if let .op o := d.head then
        x ← match ← minimumTerm s o d.subs with
          | some y => pure y
          | none => mkT s o (← subsOf d)
      target := some x
      break
  if let some x := target then
    modT x fun d => { d with usedeq := some used }
    result ← coindNf g m s x assume valid
    modT result fun d => { d with changed := true }
  else
    let d ← getT result
    if let .op o := d.head then
      if valid.contains o then
        let mut args := #[]
        let mut changed := false
        for k in ← subsOf d do
          let a ← coindNf g m s k assume valid
          let ad ← getT a
          if !flag && ad.coindAssume then
            flag := true
            for u in ad.usedeq.getD #[] do if !used.contains u then used := used.push u
          changed := changed || ad.changed
          args := args.push a
        result ← mkT s o args
        if changed then result ← coindNf g m s result assume valid
  if flag then modT result fun d => { d with coindAssume := true, usedeq := some used }
  return result

private def dashes : String := "-----------------------------------------"

/-- Expand a goal by one operation of the cobasis: none when it fails. -/
def expandBy (g : Engine) (m : ModId) (p : Goal) (assume : Array Equation) (o : Op)
    (valid : Array Op) (trace : Bool) : M (Option (Array Goal)) := do
  let s ← getMod m
  let mut pool := #[]
  for i in [0:o.arity] do
    if !(s.isSub (← getT p.left).sort o.args[i]! && s.isSub (← getT p.right).sort o.args[i]!) then
      continue
    if trace then
      putLn (format s!"target is: {← strT p.oldLeft} == {← strT p.oldRight}")
      putLn s!"expand by: {← s.opStr o}"
    let (t0, vars) ← createTerm o p.vars
    let mut t := t0
    if !o.res.isHidden then
      let mut h : Subst := #[]
      for j in [0:o.arity] do
        if j != i then
          let c ← newOp s!"~sysconst~{o.args[j]!.name}-{j}" #[] o.args[j]! none
          if let some v := (← getT (← kids t)[j]!).var? then h := h.put v (← mk0 c)
      t ← substT s h t
    let some x := (← getT (← kids t)[i]!).var? | continue
    let oldLeft ← substVar (some s) t x p.oldLeft
    let oldRight ← substVar (some s) t x p.oldRight
    let mut l ← normalForm m (← copyT (some s) oldLeft)
    let mut r ← normalForm m (← copyT (some s) oldRight)
    let sayNf : M Unit := do
      let a ← strT l
      let b ← strT r
      putLn s!"     nf: {format (if a.length < b.length then a else b) 7}"
    if o.res.isHidden && (← eqS s l r) then
      if trace then
        putLn "reduced to: true"
        sayNf
        putLn dashes
      continue
    l ← coindNf g m s l assume valid
    r ← coindNf g m s r assume valid
    let ld ← getT l
    let rd ← getT r
    let mut used := ld.usedeq.getD #[]
    for u in rd.usedeq.getD #[] do if !used.contains u then used := used.push u
    let head := if ld.coindAssume || rd.coindAssume
      then s!"deduced using ({", ".intercalate used.toList}) : " else "reduced to: "
    cleanCache
    let same ← eqS s l r
    if trace && !same then putLn (format s!"{head}{← strT l} == {← strT r}")
    if o.res.isHidden && !same then
      pool := pool.push { sort := p.sort, left := l, right := r, oldLeft, oldRight, vars }
    else if !ld.sort.isHidden && !same then
      if trace then putLn dashes
      return none
    else if trace then
      putLn s!"{head}true"
      sayNf
    if trace then putLn dashes
  return some pool

/-- Prove `left == right` by coinduction; both are reduced first. -/
def behavioralReduce (m : ModId) (left right : TermId) (trace : Bool) : M Bool := do
  let s ← getMod m
  -- the two sides are reduced on their own, not as parts of the equation
  modT left fun d => { d with parent := none }
  modT right fun d => { d with parent := none }
  let oldLeft ← copyT (some s) left
  let l ← normalForm m left
  let oldRight ← copyT (some s) right
  let r ← normalForm m right
  cleanCache
  if ← eqS s l r then return true
  let sort := (← getT l).sort
  if !(sort == (← getT r).sort && sort.isHidden) then return false
  let ref ← IO.mkRef #[]
  let cobasis ← getCobasis m (some ref)
  let valid ← ref.get
  let g ← Engine.new m
  let mut assume := #[← newEqn l r]
  if trace then
    putLn (format s!"reduced to: {← strT l} == {← strT r}")
    putLn dashes
    putLn (format s!"add rule (C1) : {(← eqnStr assume[0]!).drop 3}")
    putLn dashes
  let mut goals := #[{ sort, left := l, right := r, oldLeft, oldRight, vars := #[] : Goal }]
  let start ← io IO.monoMsNow
  let mut i := 0
  while i < goals.size do
    let mut new := #[]
    for o in cobasis do
      let some l ← expandBy g m goals[i]! assume o valid trace | return false
      new := new ++ l
    for x in new do
      let e ← newEqn x.left x.right
      assume := assume.push e
      goals := goals.push x
      if trace then
        putLn (format s!"add rule (C{assume.size}) : {(← eqnStr e).drop 3}")
        putLn dashes
    i := i + 1
    if (← io IO.monoMsNow) - start > 600000 then
      fail .mod "timeout: BOBJ could not determine the result"
  return true

end Bobj
