import Bobj.Module

/-! # Views and instances of parameterized modules -/

namespace Bobj

/-! ## Views -/

def lookupP [BEq α] (l : Array (α × β)) (a : α) : Option β := (l.find? (·.1 == a)).map (·.2)

def putP [BEq α] (l : Array (α × β)) (a : α) (b : β) : Array (α × β) :=
  match l.findIdx? (·.1 == a) with
  | some i => l.modify i fun (k, _) => (k, b)
  | none => l.push (a, b)

namespace ViewData
def sortOf (v : ViewData) (s : Srt) : Option Srt := lookupP v.sortMap s
def opOf (v : ViewData) (o : Op) : Option Op := lookupP v.opMap o
def imgSort (v : ViewData) (s : Srt) : Srt := (v.sortOf s).getD s
end ViewData

def copyForView (m : ModId) : M ModId := do
  let s ← getMod m
  let r ← newMod s.ty s.name
  importModule r m
  return r

def newView (name : String) (source target : ModId) : M ViewId := do
  allocView { name, source, target, smodule := ← copyForView source, tmodule := ← copyForView target }

def addSortMap (v : ViewId) (a b : Srt) : M Unit := do
  let d ← getView v
  if !d.allowSortDef then
    fail .view "A default mapping is defined alreday, no more  sort mapping can be defined"
  if !(← getMod d.source).hasSort a then
    fail .view s!"Sort {a.name} not in source {← modName d.source}"
  if !(← getMod d.target).hasSort b then
    fail .view s!"Sort {b.name} not in target {← modName d.target}"
  match d.sortOf a with
  | some t => if t != b then fail .view s!"A mapping for {a.name} already exists"
  | none => modView v fun d => { d with sortMap := d.sortMap.push (a, b) }

def isMapTo (v : ViewId) (a b : Srt) : M Bool := do
  let d ← getView v
  let t ← getMod d.target
  match d.sortOf a with
  | some s => return t.isSub b s
  | none =>
    if a == b then return true
    if t.hasSort a then return t.isSub b a || t.isSub a b
    return false

def addOpMap (v : ViewId) (a b : Op) : M Unit := do
  let d ← getView v
  let src ← getMod d.source
  let tgt ← getMod d.target
  if !src.hasOp a then fail .view s!"Operation {a.name} not in the source {src.name}"
  if !tgt.hasOp b then fail .view s!"Operation {b.name} not in the target {tgt.name}"
  match d.opOf a with
  | some t => if t != b then fail .view s!"A mapping for {a.name} already exists"
  | none =>
    if d.sortMap.isEmpty && d.allowSortDef then
      modView v fun d => { d with allowSortDef := false, sortMap := #[(src.principal, tgt.principal)] }
    if a.arity != b.arity then
      fail .view s!"The arities of the opeartions {a.cleanName} and {b.cleanName} are different"
    for i in [0:a.arity] do
      if !(← isMapTo v a.args[i]! b.args[i]!) then
        modView v fun d => { d with sortMap := putP d.sortMap a.args[i]! b.args[i]! }
    if !(← isMapTo v a.res b.res) then
      modView v fun d => { d with sortMap := putP d.sortMap a.res b.res }
    modView v fun d => { d with opMap := d.opMap.push (a, b) }

def addTrans (v : ViewId) (a b : TermId) : M Unit :=
  modView v fun d => { d with trans := d.trans.push (a, b) }

def addViewVar (v : ViewId) (x : Var) : M Unit := do
  let d ← getView v
  addVar d.smodule x
  let map (s : Srt) (same : Bool) : M Unit := do
    let y ← if same then pure x else newVar x.name s
    if (← tryOpt (addVar d.tmodule y)).isSome then
      modView v fun d => { d with varMap := d.varMap.push (x, y) }
  match d.sortOf x.sort with
  | some s => map s false
  | none =>
    let t ← getMod d.tmodule
    if t.hasSort x.sort then map x.sort true
    else if (← getMod d.smodule).principal == x.sort && d.sortMap.isEmpty then map t.principal false

/-- `isAbleToMap` -/
private def fits (d : ViewData) (a b : Op) : Bool := Id.run do
  if a.arity != b.arity then return false
  for i in [0:a.arity] do
    if let (some x, some y) := (d.sortOf a.args[i]!, d.sortOf b.args[i]!) then
      if x != y then return false
  return d.sortOf a.res == some b.res

/-- Complete a view: find the images that were not given. -/
def validate (v : ViewId) : M Unit := do
  let d0 ← getView v
  let src ← getMod d0.source
  let tgt ← getMod d0.target
  let putS (a b : Srt) := modView v fun d => { d with sortMap := putP d.sortMap a b }
  for i in [0:src.sorts.size] do
    let a := src.sorts[i]!
    let d ← getView v
    if (d.sortOf a).isSome then continue
    if a == src.principal then putS a tgt.principal; continue
    if tgt.hasSort a then putS a a; continue
    let same := tgt.sortNamed a.name
    if same.size == 1 then putS a same[0]!; continue
    let below := src.directSubs a
    if below.size == 1 then
      if let some t := d.sortOf below[0]! then
        let up := tgt.directSupers t
        if up.size == 1 then putS a up[0]!; continue
    -- the sorts in the order of their declaration
    let mut count : Int := -1
    let mut done := false
    let hasNum := tgt.sysSortNamed "Int" "INT" || tgt.sysSortNamed "Nat" "NAT"
    for j in [2:tgt.sorts.size] do
      let b := tgt.sorts[j]!
      if !b.mod.isAnnot then
        if b.mod.isAtom && (b.mod.isAtomOf "INT" || b.mod.isAtomOf "NAT") && hasNum then continue
        count := count + 1
        if count == (i : Int) - 2 then putS a b; done := true; break
      else if let some x := src.sorts[j]? then
        if x.mod.isAnnot && x.mod.atomStr? == b.mod.atomStr? then count := count + 1
    if !done then fail .view s!"no mapping for {sortText a} in {src.name}"
  for a in src.ops do
    let d ← getView v
    if (d.opOf a).isSome || (← d.trans.anyM fun (l, _) => topIs l a.key) then continue
    let putO (b : Op) := modView v fun d => { d with opMap := d.opMap.push (a, b) }
    let l := (tgt.opsNamed a.name).filter (fits d a)
    if l.size == 1 then putO l[0]!; continue
    if l.isEmpty then
      let args := a.args.map fun s => (d.sortOf s).getD s
      let l := match d.sortOf a.res with | some r => tgt.opsBy args r | none => #[]
      if l.size == 1 then putO l[0]!; continue
    else if let some b := l.find? fun b => d.sortOf a.res == some b.res then
      putO b; continue
    fail .view s!"no mapping for {← opFullStr a}"

/-! ## Images under a view -/

partial def imgOp (d : ViewData) (o : Op) : M Op := do
  if let some r := d.opOf o then return r
  let n ← deriveOp o o.name (o.args.map d.imgSort) (d.imgSort o.res) o.mod?
  let a ← getAttr o
  let i ← a.id.mapM (imgOp d)
  let j ← a.implicitId.mapM (imgOp d)
  modAttr n fun x => { x with id := i, implicitId := j }
  return n

partial def imgTerm (d : ViewData) (s : ModData) (t : TermId) : M TermId := do
  for (l, r) in d.trans do
    if let some h ← plainMatch s t l then
      let mut n : Subst := #[]
      for (v, x) in h do
        let x ← imgTerm d s x
        if let some w := lookupP d.varMap v then n := n.push (w, x)
      return ← substT (← getMod d.tmodule) n r
  let td ← getT t
  match td.head with
  | .var v => tVar (← newVar v.name (d.imgSort v.sort))
  | .op o =>
    let ks ← (← subsOf td).mapM (imgTerm d s)
    mkT s (← imgOp d o) ks

/-- The image of a module, with the operations that are mapped to terms removed. -/
def imgModule (v : ViewId) (m : ModId) : M ModId := do
  let d ← getView v
  let x ← getMod m
  let r ← newMod x.ty x.name
  for so in x.sorts do addSort r (d.imgSort so)
  let mut subs : SubS := {}
  for (p, l) in x.subs.ents do
    for c in l do
      match subs.add (d.imgSort p) (d.imgSort c) with
      | some s => subs := s
      | none => fail .sig s!"contradiction subsort: {p.name} and {p.name}"
  modMod r fun s => { s with subs }
  for y in x.vars do addVar r (← newVar y.name (d.imgSort y.sort))
  for o in x.ops do
    let gone ← d.trans.anyM fun (l, _) => topIs l o.key
    if gone then continue
    let o ← imgOp d o
    if !(← getMod r).hasOp o then addOp r o
  let s ← getMod r
  for e in x.eqs do pushEqnNew r (← e.mapM (imgTerm d s))
  for e in x.geqs do pushGeneral r (← e.mapM (imgTerm d s))
  modMod r fun s => { s with qid := x.qid.map (·.map d.imgSort) }
  return r

/-- Copy all maps of a view into another one, changed by the functions. -/
def copyMaps (d : ViewData) (r : ViewId) (fs gs : Srt → M Srt) (fo go : Op → M Op)
    (ft gt : TermId → M TermId) (quiet : Bool := false) : M Unit := do
  for (a, b) in d.sortMap do addSortMap r (← fs a) (← gs b)
  for (a, b) in d.opMap do
    let a ← fo a
    let b ← go b
    if quiet then discard <| tryOpt (addOpMap r a b) else addOpMap r a b
  for (a, b) in d.trans do addTrans r (← ft a) (← gt b)

/-- `getImage(View)`: apply the view `v` to both sides of `w`. -/
def imgView (v w : ViewId) : M ViewId := do
  let d ← getView v
  let e ← getView w
  let ns ← imgModule v e.source
  let nt ← imgModule v e.target
  let r ← newView "" ns nt
  let ss ← getMod ns
  let st ← getMod nt
  let f (s : Srt) : M Srt := return d.imgSort s
  copyMaps e r f f (imgOp d) (imgOp d) (imgTerm d ss) (imgTerm d st)
  return r

/-- `addNotation`: annotate the source, and the target when `flag` is given. -/
def addNotation (v : ViewId) (n : String) (flag : Option String) (env : Env) : M ViewId := do
  let d ← getView v
  let src ← annotateModule d.source n env
  let tgt ← match flag with | some f => annotateModule d.target f env | none => pure d.target
  let r ← newView d.name src tgt
  let sm ← getMod d.smodule
  for x in sm.vars do addViewVar r (← x.reSort (x.sort.annotate n env))
  let f (s : Srt) : M Srt := return s.annotate n env
  let g (s : Srt) : M Srt := return match flag with | some k => s.annotate k env | none => s
  let go (o : Op) : M Op := match flag with | some k => o.annotate k env | none => return o
  copyMaps d r f g (·.annotate n env) go
    (mapT sm (·.annotate n env) (·.annotate n env)) pure (quiet := true)
  return r

/-- `copy(newName)`: the same view with another name. -/
def renameView (v : ViewId) (name : String) : M ViewId := do
  allocView { ← getView v with name }

/-- `aliasModuleName` -/
def aliasModuleName (v : ViewId) (n : String) : M ViewId := do
  let d ← getView v
  let sn ← modName d.source
  let tn ← modName d.target
  let nn := MName.atom n [sn]
  let ns ← changeModuleName d.source sn nn nn
  let nt ← changeModuleName d.target tn nn nn
  let r ← newView "" ns nt
  let ss ← getMod ns
  let st ← getMod nt
  copyMaps d r (fun s => return s.ch sn nn) (fun s => return s.ch tn nn) (·.ch sn nn) (·.ch tn nn)
    (mapT ss (·.ch sn nn) (·.ch sn nn)) (mapT st (·.ch tn nn) (·.ch tn nn))
  return r

/-- First `v`, then `w`. -/
def composeViews (v w : ViewId) : M ViewId := do
  let d ← getView v
  let e ← getView w
  let tn ← modName d.target
  let en ← modName e.source
  if tn != en then
    fail .view s!"can not make composition of the views: {tn} with {en}"
  let sn ← modName d.source
  let etn ← modName e.target
  let wn := if e.name.isEmpty then etn.str else e.name
  -- `isIdentity()`: the annotations of parameters do not count
  let bare (m : MName) : MName := if m.isAnnot then m.subs.head?.getD m else m
  let name :=
    if d.name.isEmpty then wn
    else if d.name == tn.str && bare sn == bare tn then (if sn == tn then e.name else wn)
    else if e.name.isEmpty then d.name
    else s!"{d.name} * {e.name}"
  let r ← newView name d.source e.target
  for (a, b) in d.sortMap do
    let some c := e.sortOf b | fail .view s!"no mapping for {b.name}"
    addSortMap r a c
  let sm ← getMod (← getView r).smodule
  for (a, b) in d.opMap do
    match e.opOf b with
    | some c => addOpMap r a c
    | none =>
      -- the operation is mapped to a term
      if a.isConst then addTrans r (← mk0 a) (← imgTerm e sm (← mk0 b))
      else fail .view s!"no mapping for {b.name}"
  for (a, b) in d.trans do addTrans r a (← imgTerm e sm b)
  return r

/-- `Module.getView(from, to)`: for two views with one source, the view from
the target of the first to the target of the second. -/
def viewBetween (v w : ViewId) : M ViewId := do
  let d ← getView v
  let e ← getView w
  let tn ← modName e.target
  let r ← newView tn.str d.target e.target
  let src ← getMod d.source
  let bad := do fail .view s!"failed to create a view from {← modName d.target} to {tn}"
  for a in src.sorts do
    match d.sortOf a, e.sortOf a with
    | some x, some y => addSortMap r x y
    | _, _ => bad
  let tgt ← getMod e.target
  for o in src.ops do
    let some x := d.opOf o | bad
    match e.opOf o with
    | some y => addOpMap r x y
    | none =>
      if !o.isConst then bad
      if let some t ← tryOpt (do imgTerm e tgt (← mk0 o)) then addTrans r (← mk0 x) t
  return r

def viewStr (v : ViewId) (depth : Nat := 0) : M String := do
  let rec go (v : ViewId) (fuel : Nat) : M String := do
    let d ← getView v
    let sn := (← modName d.source).str
    let tn := (← modName d.target).str
    let head := if d.morphism then "   morph " else "   view "
    let mut r :=
      if sn.length + tn.length + d.name.length + 12 > 80 then
        s!"{head}{d.name}\n         from {sn}\n         to {tn}"
      else if d.name.isEmpty then s!"{head}from {sn} to {tn}"
      else s!"{head}{d.name} from {sn} to {tn}"
    r := r ++ " is \n"
    if let fuel + 1 := fuel then
      if !d.views.isEmpty && d.morphism then
        r := r ++ "      [ \n"
        for w in d.views do
          for l in tokenize (← go w fuel) (· == '\n') do r := r ++ "      " ++ l ++ "\n"
        r := r ++ "      ]\n"
    if d.recSorts.isEmpty && d.recOps.isEmpty && d.recTerms.isEmpty then
      for v in (← getMod d.smodule).vars do r := r ++ s!"      var {v.name} : {v.sort.name}.\n"
      for (a, b) in d.sortMap do
        if !(a.sys && a == b) then r := r ++ s!"      {sortText a} to {sortText b} .\n"
      for (a, b) in d.opMap do
        if !(a == b && (← a.isSys)) then r := r ++ s!"      op {a.name} to {b.name} .\n"
      for (a, b) in d.trans do r := r ++ s!"      op {← strT a} to {← strT b} .\n"
      return r ++ "   endv\n"
    let ss ← getMod d.source
    let st ← getMod d.target
    for (a, b) in d.recSorts do r := r ++ s!"      sort {ss.sortStr a} to {st.sortStr b} .\n"
    for (a, b) in d.recOps do r := r ++ s!"      op {a.name} to {b.name} .\n"
    for (a, b) in d.recTerms do r := r ++ s!"      op {← strT a} to {← strT b} .\n"
    return r ++ "   endv\n"
  go v (depth + 20)

/-- `record()`: remember the map as it was given. -/
def recordView (v : ViewId) : M Unit :=
  modView v fun d => { d with recSorts := d.sortMap, recOps := d.opMap, recTerms := d.trans }

/-- `getViewFor`: the view that is found by names alone. -/
def viewFor (m param : ModId) : M (Option ViewId) := do
  let v ← newView (← modName m).str param m
  return (← tryOpt (validate v)).map fun _ => v

def viewArg (v : ViewId) : M MArg := do
  let d ← getView v
  return .view d.name v (← modName d.source) (← modName d.target)

/-- The view of an argument; a changed name gives a copy. -/
def argView (a : MArg) : M ViewId := do
  match a with
  | .view n i _ _ => if (← getView i).name == n then return i else renameView i n
  | .mod _ => fail .mod "system error"

/-! ## Default modules -/

@[extern "bobj_default_module"]
opaque defaultModule (name : String) : M (Option ModId)

/-! ## Instances -/

abbrev Bindings := Array (MName × ModId)

def Bindings.env (b : Bindings) : M Env := b.mapM fun (n, m) => return (n, (← getMod m).ty)

mutual

/-- Instantiate the first group of parameters by the modules `mods`, whose
properties hold the views; `nots` are their own annotations. -/
partial def instanceBy (m : ModId) (mods : Array ModId) (nots : Array (Option String))
    (env : Env) (high : Bool) : M ModId := do
  let mut c ← cloneMod m
  let names := (← getMod m).paraNames
  for i in [0:mods.size] do
    let some n := names[i]? | break
    if ← mods.anyM fun x => return (← getMod x).hasAnnotation n then
      c ← changeParameterName c n s!"M{← newUid}"
  instanceBy1 c mods nots env high

partial def instanceBy1 (m : ModId) (mods : Array ModId) (nots : Array (Option String))
    (env : Env) (high : Bool) : M ModId := do
  let me ← getMod m
  let _ := high
  let args ← mods.toList.mapM fun x => do
    match (← getMod x).view with
    | some v => viewArg v
    | none => return .mod (← modName x)
  let resName := me.name.inst args
  let mut result ← newMod me.ty resName
  importModule result m
  let some levels := me.levels | fail .mod s!"{me.name} is not parameterized"
  if levels.isEmpty || mods.size != levels[0]! then
    fail .mod s!"expect {levels[0]?.getD 0} parameters when instantiate {me.name}"
  let paramOf (i : Nat) := me.paraMods[i]!
  let mut parts := #[]
  for i in [0:mods.size] do
    if !(← isParameterized (paramOf i)) then importModule result mods[i]!
  if let some b := me.bindings then
    let mut newenv := b
    let mut oldenv := b
    for i in [0:mods.size] do
      let p := paramOf i
      let pn := me.paraNames[i]!
      let pd ← getMod p
      if (← isParameterized p) && !(← isParameterized mods[i]!) then
        fail .mod s!"{← modName mods[i]!} can not be used to instanciate the parameter {pd.name}"
      let nn := pd.name.annotate pn
      let mut tmp ← changeModuleName p pd.name nn nn
      for z in pd.protects do
        tmp ← changeModuleName p z (z.annotate pn) (← modName tmp)
      newenv := newenv.push (.atom pn, mods[i]!)
      oldenv := oldenv.push (.atom pn, tmp)
    let mut pviews : Array ViewId := #[]
    modRec fun r => { r with instDepth := r.instDepth + 1 }
    let envs ← IO.mkRef newenv
    for mn in me.protects do
      let (tmp, v0) ← getModule mn envs oldenv
      let mut v := v0
      for w in pviews do v ← imgView w v
      pviews := pviews.push v
      result ← imgModule v result
      importModule result tmp
      -- for the reader: as the part was made, not what the earlier parts left to do
      parts := parts.push (mn, v0, tmp)
    modRec fun r => { r with instDepth := r.instDepth - 1 }
  for i in [0:mods.size] do
    let p := paramOf i
    let pn := me.paraNames[i]!
    let pd ← getMod p
    let x ← getMod mods[i]!
    if x.ty > pd.ty then
      fail .mod s!"can't instanciate {me.name} because {x.name} is more general than {pd.name}"
    let v ← match x.view with
      | some v => pure v
      | none => match ← viewFor mods[i]! p with
        | some v => pure v
        | none => fail .mod s!"{x.name} is not an instance of {pd.name}"
    let vname := (← getView v).name
    let named := x.view.isSome && !vname.isEmpty && !vname.contains ':'
    if ← isParameterized p then continue
    let v ← addNotation v pn nots[i]! env
    result ← imgModule v result
    if nots[i]!.isNone && (← isBuiltIn mods[i]!) && !(← getMod result).protects.contains x.name then
      modMod result fun s => { s with protects := s.protects.push x.name }
    let tmpName := pd.name.annotate pn
    let new ← if named then pure (MName.atom vname) else pure (x.name.withView (← viewArg v))
    result ← changeModuleName result tmpName new (← modName result)
  result ← changeAbsModuleName result me.name resName resName
  if levels.size > 1 then
    -- keep the remaining groups of parameters
    for i in [levels[0]!:me.paraNames.size] do
      let mut pm := me.paraMods[i]!
      for j in [0:levels[0]!] do
        if (← getMod pm).hasAnnotation me.paraNames[j]! then
          if let some v := (← getMod mods[j]!).view then
            let vname := (← getView v).name
            let v ← addNotation v me.paraNames[j]! none env
            let d ← getView v
            let tn ← modName d.target
            let sn ← modName d.source
            pm ← cloneMod pm
            importModule pm d.target
            pm ← imgModule v pm
            let tname ← if !vname.isEmpty && !vname.contains ':'
              then pure ((MName.atom vname).withView (← viewArg v)) else pure (tn.withView (← viewArg v))
            pm ← changeModuleName pm sn tn ((← modName pm).ch sn tname)
      modMod result fun s => { s with
        paraNames := s.paraNames.push me.paraNames[i]!, paraMods := s.paraMods.push pm }
    let rest := levels.extract 1 levels.size |>.map (· - levels[0]!)
    modMod result fun s => { s with levels := some rest }
  if ← recording then
    modRec fun r => if r.quiet > 0 then r else
      { r with insts := r.insts.push { depth := r.instDepth, generic := m, result, names := me.paraNames, args := mods, parts } }
  return result

/-- Evaluate a module name in changed bindings; also gives the view from the
module in the old bindings to the one in the new bindings. -/
partial def getModule (mn : MName) (newenv : IO.Ref Bindings) (oldenv : Bindings) :
    M (ModId × ViewId) := do
  match mn.node with
  | .atom a subs =>
    let found ← match lookupP (← newenv.get) mn with
      | some m => pure (some m)
      | none => if subs.isEmpty then defaultModule a else pure none
    match found with
    | some m =>
      let v ← newView "" m m
      validate v
      return (← cloneMod m, v)
    | none =>
      let some n := subs.head? | fail .mod s!"unknown module {mn}"
      let (m, v) ← getModule n newenv oldenv
      let v ← aliasModuleName v a
      let old ← modName m
      let nn := MName.atom a [old]
      let m ← changeModuleName m old nn nn
      newenv.modify (putP · nn m)
      return (← cloneMod m, v)
  | .annot a name =>
    let map ← Bindings.env oldenv
    let (m, tv) ← getModule name newenv oldenv
    let m ← annotateModule m a map
    let t ← match lookupP (← newenv.get) (.atom a) with
      | some x => cloneMod x
      | none => cloneMod m
    let v ← match (← getMod t).view with
      | some v => pure v
      | none => do
        let v ← newView "" m t
        validate v
        pure v
    let r ← if name.isAtom then do
        let r ← addNotation v a none map
        let n := (← getView v).name
        modView r fun d => { d with name := n }
        pure r
      else do
        let v ← if (← modName (← getView v).source) != name then composeViews tv v else pure v
        addNotation v a none map
    modMod t fun s => { s with view := some r }
    return (t, r)
  | .inst main args => getInstance main args newenv oldenv
  | .sum a b =>
    let (m1, v1) ← getModule a newenv oldenv
    let (m2, v2) ← getModule b newenv oldenv
    let m ← newMod (max (← getMod m1).ty (← getMod m2).ty) (a.sum b)
    protectedImport m m1
    protectedImport m m2
    let r ← newView "" m m
    for v in [v1, v2] do
      let d ← getView v
      modView r fun x => { x with sortMap := x.sortMap ++ d.sortMap, opMap := x.opMap ++ d.opMap }
    return (m, r)
  | .ren .. => fail .mod s!"renamed module {mn} inside of an instance"

partial def getInstance (main : MName) (args : List MArg) (newenv : IO.Ref Bindings)
    (oldenv : Bindings) : M (ModId × ViewId) := do
  let key := if main.isAnnot then .atom (main.atomStr?.getD "") else main
  let (some newM, some oldM) := (lookupP (← newenv.get) key, lookupP oldenv key)
    | fail .mod s!"unknown module {main}"
  let oldName ← modName oldM
  let newName ← modName newM
  let mv0 ← match (← getMod newM).view with
    | none => do
      let v ← newView "" oldM newM
      validate v
      pure v
    | some v =>
      if (← modName (← getView v).source) != oldName then
        let (_, w) ← getModule oldName newenv oldenv
        pure w
      else pure v
  let map ← Bindings.env oldenv
  let mv ← if main.isAnnot then renameView (← addNotation mv0 key.str none map) "" else pure mv0
  let mut newMods := #[]
  let mut newViews := #[]
  let mut oldMods := #[]
  let mut oldViews := #[]
  let mut views := #[]
  for i in [0:args.length] do
    let some arg := args[i]? | break
    let ov ← argView arg
    validate ov
    let om := (← getView ov).target
    let (nm, nv) ← getModule (← modName om) newenv oldenv
    let nm ← cloneMod nm
    views := views.push (← renameView nv "")
    let mut nm := nm
    let mut nv ← composeViews ov nv
    if let (some p, some q) := ((← getMod oldM).paraMods[i]?, (← getMod newM).paraMods[i]?) then
      let pn ← modName p
      if pn != (← modName q) then
        -- the parameter itself has changed, by an earlier group of arguments
        let (_, w) ← getModule pn newenv oldenv
        nv ← viewBetween w nv
        nm ← cloneMod (← getView nv).source
    modMod nm fun s => { s with view := some nv }
    -- the old argument needs its view as well
    let om ← cloneMod om
    modMod om fun s => { s with view := some ov }
    oldMods := oldMods.push om
    oldViews := oldViews.push ov
    newMods := newMods.push nm
    newViews := newViews.push nv
  let none' := Array.replicate args.length none
  let newR ← instanceBy newM newMods none' map false
  modRec fun r => { r with quiet := r.quiet + 1 }
  let oldR ← instanceBy oldM oldMods none' map false
  modRec fun r => { r with quiet := r.quiet - 1 }
  let r ← newView "" oldR newR
  for v in views do
    let d ← getView v
    for (a, b) in d.sortMap do addSortMap r a b
    for (a, b) in d.opMap do addOpMap r a b
    for (a, b) in d.trans do addTrans r a b
  let oldRN ← modName oldR
  let newRN ← modName newR
  let sOld ← getMod oldR
  let sNew ← getMod newR
  let mut ovs := #[]
  let mut nvs := #[]
  for i in [0:newViews.size] do
    let on := (← getMod oldM).paraNames[i]!
    let nn := (← getMod newM).paraNames[i]!
    ovs := ovs.push (← getView (← addNotation oldViews[i]! on none map))
    nvs := nvs.push (← getView (← addNotation newViews[i]! nn none map))
  let md ← getView mv
  let restNames (m r : ModId) : M (Array (MName × MName)) := do
    let d ← getMod m
    let e ← getMod r
    let mut l := #[]
    for i in [0:e.paraNames.size] do
      let k := args.length + i
      if let (some p, some n, some q) := (d.paraMods[k]?, d.paraNames[k]?, e.paraMods[i]?) then
        l := l.push ((← modName p).annotate n, (← modName q).annotate e.paraNames[i]!)
    return l
  for (a, b) in md.sortMap do
    if a.mod.isAnnot then
      let fa := sOld.sortNamed a.name
      let fb := sNew.sortNamed b.name
      if fa.size == 1 && fb.size == 1 then addSortMap r fa[0]! fb[0]!
      continue
    let a := ovs.foldl (fun a v => v.imgSort a) a
    let b := nvs.foldl (fun b v => v.imgSort b) b
    addSortMap r (a.ch oldName oldRN) (b.ch newName newRN)
  for (a, b) in md.opMap do
    if a.mod.isAnnot then
      let fa := sOld.opsNamed a.name
      let fb := sNew.opsNamed b.name
      if fa.size == 1 && fb.size == 1 then addOpMap r fa[0]! fb[0]!
      continue
    let a ← ovs.foldlM (fun a v => imgOp v a) a
    let b ← nvs.foldlM (fun b v => imgOp v b) b
    let mut a ← a.ch oldName oldRN
    let mut b ← b.ch newName newRN
    -- the groups of parameters that remain have changed names
    if ← isParameterized oldR then
      for (x, y) in ← restNames oldM oldR do a ← a.ch x y
      for (x, y) in ← restNames newM newR do b ← b.ch x y
    addOpMap r a b
  for (a, b) in md.trans do
    let a ← ovs.foldlM (fun a v => imgTerm v sOld a) a
    let b ← nvs.foldlM (fun b v => imgTerm v sOld b) b
    let a ← mapT sOld (·.ch oldName oldRN) (·.ch oldName oldRN) a
    let b ← mapT sNew (·.ch newName newRN) (·.ch newName newRN) b
    addTrans r (← normalizeT sOld a) (← normalizeT sNew b)
  for (x, y) in md.varMap do
    let a := sOld.sortNamed x.sort.name
    let b := sNew.sortNamed y.sort.name
    if a.size != 1 then fail .mod s!"{x.name}"
    if b.size != 1 then fail .mod s!"{y.name}"
    let x ← newVar x.name a[0]!
    let y ← newVar y.name b[0]!
    modView r fun d => { d with varMap := d.varMap.push (x, y) }
  validate r
  modMod newR fun s => { s with view := some r }
  return (newR, r)

/-- `normalize`: use the operations of the module, found by name if needed. -/
partial def normalizeT (s : ModData) (t : TermId) : M TermId := do
  let d ← getT t
  match d.head with
  | .var v =>
    if s.hasSort v.sort then return t
    let l := s.sortNamed v.sort.name
    if l.size == 1 then tVar (← newVar v.name l[0]!) else fail .term s!"var {v.name}"
  | .op o =>
    let o ← if s.hasOp o then pure o else do
      let l := s.opsNamed o.name
      if l.size == 1 then pure l[0]! else fail .term (← opFullStr o)
    mkT s o (← (← subsOf d).mapM (normalizeT s))
end

/-- `View.instanceBy`: a view between parameterized modules, instantiated. -/
def instanceView (v : ViewId) (mods : Array ModId) (nots : Array (Option String)) (env : Env) :
    M ViewId := do
  let d ← getView v
  let some main := d.main | fail .view "the view has no parameters"
  let md ← getMod main
  if mods.size != md.paraMods.size then fail .view s!"expect {md.paraMods.size} parameters"
  let mut names := #[]
  for i in [0:mods.size] do
    match nots[i]! with
    | some n => names := names.push (MName.atom n)
    | none =>
      let some w := (← getMod mods[i]!).view | fail .view "null"
      names := names.push ((MName.atom (← getView w).name).withView (← viewArg w))
  let mut ns ← cloneMod d.source
  let mut nt ← cloneMod d.target
  let mut views := #[]
  let mut tmps := #[]
  for i in [0:mods.size] do
    let p := md.paraMods[i]!
    let pn := md.paraNames[i]!
    let w ← match (← getMod mods[i]!).view with
      | some w => pure w
      | none => match ← viewFor mods[i]! p with
        | some w => pure w
        | none => fail .view s!"{← modName mods[i]!} is not an instance of {← modName p}"
    let w ← addNotation w pn nots[i]! env
    views := views.push (← getView w)
    ns ← imgModule w ns
    nt ← imgModule w nt
    let tmp := (← modName p).annotate pn
    tmps := tmps.push tmp
    ns ← changeModuleName ns tmp names[i]! ((← modName ns).ch tmp names[i]!)
    nt ← changeModuleName nt tmp names[i]! ((← modName nt).ch tmp names[i]!)
    if nots[i]!.isNone then
      importModule ns mods[i]!
      importModule nt mods[i]!
  let vns ← mods.toList.mapM fun m => do
    match (← getMod m).view with | some w => return (← getView w).name | none => return ""
  let r ← newView s!"{d.name}[{", ".intercalate vns}]" ns nt
  let fs (s : Srt) : M Srt := do
    let mut s := s
    for i in [0:views.size] do s := (views[i]!.imgSort s).ch tmps[i]! names[i]!
    return s
  let fo (o : Op) : M Op := do
    let mut o := o
    for i in [0:views.size] do o ← (← imgOp views[i]! o).ch tmps[i]! names[i]!
    return o
  let ft (m : ModId) (t : TermId) : M TermId := do
    let s ← getMod m
    let mut t := t
    for i in [0:views.size] do
      t ← imgTerm views[i]! s t
      t ← mapT s (·.ch tmps[i]! names[i]!) (·.ch tmps[i]! names[i]!) t
    return t
  copyMaps d r fs fs fo fo (ft ns) (ft nt)
  return r

end Bobj
