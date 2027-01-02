(** Views, and instances of parameterized modules. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util Names State Signature Term Engine Module Builtin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** * Views *)

Definition sort_of (v : ViewData) (s : Srt) : option Srt := lookupP srt_eqb (v_sortMap v) s.
Definition op_of (v : ViewData) (o : Op) : option Op := lookupP op_eqb (v_opMap v) o.
Definition img_sort (v : ViewData) (s : Srt) : Srt := odflt s (sort_of v s).

Definition copyForView (m : ModId) : M ModId :=
  let* s := getMod m in
  let* r := newMod (m_ty s) (m_name s) in
  importModule r m ;;
  ret r.

Definition newView (name : string) (source target : ModId) : M ViewId :=
  let* a := copyForView source in
  let* b := copyForView target in
  allocView (set_v_name name (set_v_source source (set_v_target target
    (set_v_smodule a (set_v_tmodule b inh))))).

Definition addSortMap (v : ViewId) (a b : Srt) : M unit :=
  let* d := getView v in
  let* src := getMod (v_source d) in
  let* tgt := getMod (v_target d) in
  if negb (v_allowSortDef d) then
    fail EView "A default mapping is defined alreday, no more  sort mapping can be defined"
  else if negb (has_sort src a) then
    fail EView (cat ["Sort "; s_name a; " not in source "; nm_str (m_name src)])
  else if negb (has_sort tgt b) then
    fail EView (cat ["Sort "; s_name b; " not in target "; nm_str (m_name tgt)])
  else
    match sort_of d a with
    | Some t => when (negb (srt_eqb t b))
                  (fail EView (cat ["A mapping for "; s_name a; " already exists"]))
    | None => modView v (upd_v_sortMap (fun l => l ++ [(a, b)]))
    end.

Definition isMapTo (v : ViewId) (a b : Srt) : M bool :=
  let* d := getView v in
  let* t := getMod (v_target d) in
  ret (match sort_of d a with
       | Some s => is_sub t b s
       | None => srt_eqb a b || (has_sort t a && (is_sub t b a || is_sub t a b))
       end).

Definition addOpMap (v : ViewId) (a b : Op) : M unit :=
  let* d := getView v in
  let* src := getMod (v_source d) in
  let* tgt := getMod (v_target d) in
  if negb (has_op src a) then
    fail EView (cat ["Operation "; o_name a; " not in the source "; nm_str (m_name src)])
  else if negb (has_op tgt b) then
    fail EView (cat ["Operation "; o_name b; " not in the target "; nm_str (m_name tgt)])
  else
    match op_of d a with
    | Some t => when (negb (op_eqb t b))
                  (fail EView (cat ["A mapping for "; o_name a; " already exists"]))
    | None =>
        when (is_nil (v_sortMap d) && v_allowSortDef d)
          (modView v (fun d => set_v_allowSortDef false
                                 (set_v_sortMap [(principal src, principal tgt)] d))) ;;
        when (negb (arity a =? arity b))
          (fail EView (cat ["The arities of the opeartions "; clean_name a; " and "; clean_name b;
                            " are different"])) ;;
        iterM (fun '(x, y) =>
          let* ok := isMapTo v x y in
          when (negb ok) (modView v (upd_v_sortMap (fun l => putP srt_eqb l x y))))
          (combine (o_args a) (o_args b) ++ [(o_res a, o_res b)]) ;;
        modView v (upd_v_opMap (fun l => l ++ [(a, b)]))
    end.

Definition addTrans (v : ViewId) (a b : TermId) : M unit :=
  modView v (upd_v_trans (fun l => l ++ [(a, b)])).

Definition addViewVar (v : ViewId) (x : Var) : M unit :=
  let* d := getView v in
  addVar (v_smodule d) x ;;
  let map_to (y : Var) : M unit :=
    let* ok := succeeds (addVar (v_tmodule d) y) in
    when ok (modView v (upd_v_varMap (fun l => l ++ [(x, y)]))) in
  match sort_of d (w_sort x) with
  | Some s => let* y := newVar (w_name x) s in map_to y
  | None =>
      let* t := getMod (v_tmodule d) in
      let* s := getMod (v_smodule d) in
      if has_sort t (w_sort x) then map_to x
      else when (srt_eqb (principal s) (w_sort x) && is_nil (v_sortMap d))
             (let* y := newVar (w_name x) (principal t) in map_to y)
  end.

(** Java's [isAbleToMap]. *)
Definition fits (d : ViewData) (a b : Op) : bool :=
  (arity a =? arity b) &&
  forallb (fun '(x, y) =>
    match sort_of d x, sort_of d y with Some x, Some y => srt_eqb x y | _, _ => true end)
    (combine (o_args a) (o_args b)) &&
  oeqb srt_eqb (sort_of d (o_res a)) (Some (o_res b)).

(** The image of the [i]-th sort by the order of the declarations. *)
Definition sort_by_order (src tgt : ModData) (i : nat) : option Srt :=
  let has_num := sys_sort_named tgt "Int" "INT" || sys_sort_named tgt "Nat" "NAT" in
  let fix go (l : list (nat * Srt)) (count : nat) : option Srt :=
    match l with
    | [] => None
    | (j, b) :: l =>
        if negb (is_annot (s_mod b)) then
          if is_atom (s_mod b) && (is_atom_of (s_mod b) "INT" || is_atom_of (s_mod b) "NAT") && has_num
          then go l count
          else if count + 2 =? i then Some b else go l (S count)
        else
          go l match nth_error (m_sorts src) j with
               | Some x => if is_annot (s_mod x) && oeqb String.eqb (atom_str (s_mod x)) (atom_str (s_mod b))
                           then S count else count
               | None => count
               end
    end in
  go (skipn 2 (zipi (m_sorts tgt))) 0.

(** Complete a view: find the images that were not given. *)
Definition validate (v : ViewId) : M unit :=
  let* d0 := getView v in
  let* src := getMod (v_source d0) in
  let* tgt := getMod (v_target d0) in
  iterM (fun '(i, a) =>
    let* d := getView v in
    let puts b := modView v (upd_v_sortMap (fun l => putP srt_eqb l a b)) in
    if is_some (sort_of d a) then ret tt
    else if srt_eqb a (principal src) then puts (principal tgt)
    else if has_sort tgt a then puts a
    else match sort_named tgt (s_name a) with
    | [b] => puts b
    | _ =>
        let up := match direct_subs src a with
                  | [x] => match sort_of d x with Some t => direct_supers tgt t | None => [] end
                  | _ => []
                  end in
        match up with
        | [b] => puts b
        | _ =>
            match sort_by_order src tgt i with
            | Some b => puts b
            | None => fail EView (cat ["no mapping for "; sort_text a; " in "; nm_str (m_name src)])
            end
        end
    end) (zipi (m_sorts src)) ;;
  iterM (fun a =>
    let* d := getView v in
    let* given := orM (ret (is_some (op_of d a))) (anyM (fun '(l, _) => topIs l (o_key a)) (v_trans d)) in
    if (given : bool) then ret tt else
    let puts b := modView v (upd_v_opMap (fun l => l ++ [(a, b)])) in
    let bad := let* s := opFullStr a in fail EView ("no mapping for " ^^ s) in
    match filter (fits d a) (ops_named tgt (o_name a)) with
    | [b] => puts b
    | [] =>
        let args := map (img_sort d) (o_args a) in
        match match sort_of d (o_res a) with Some r => ops_by tgt args r | None => [] end with
        | [b] => puts b
        | _ => bad
        end
    | l =>
        match find (fun b => oeqb srt_eqb (sort_of d (o_res a)) (Some (o_res b))) l with
        | Some b => puts b
        | None => bad
        end
    end) (m_ops src).

(** * Images under a view *)

Fixpoint imgOp_ (n : nat) (d : ViewData) (o : Op) : M Op :=
  match n with
  | 0 => out_of_gas
  | S n =>
      match op_of d o with
      | Some r => ret r
      | None =>
          let* p := deriveOp o (o_name o) (map (img_sort d) (o_args o)) (img_sort d (o_res o)) (o_modo o) id in
          let* a := getAttr o in
          let* i := omapM (imgOp_ n d) (a_id a) in
          let* j := omapM (imgOp_ n d) (a_implicitId a) in
          modAttr p (fun x => set_a_id i (set_a_implicitId j x)) ;;
          ret p
      end
  end.
Definition imgOp (d : ViewData) (o : Op) : M Op := gassed (fun n => imgOp_ n d o).

Fixpoint imgTerm_ (n : nat) (d : ViewData) (s : ModData) (t : TermId) : M TermId :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* r := firstM (fun '(l, r) =>
        let* h := plainMatch s t l in
        match h with
        | None => ret None
        | Some h =>
            let* h := foldM (fun h '(v, x) =>
              let* x := imgTerm_ n d s x in
              ret (match lookupP var_eqb (v_varMap d) v with
                   | Some w => h ++ [(w, x)] | None => h end)) [] h in
            let* tm := getMod (v_tmodule d) in
            fmap Some (substT tm h r)
        end) (v_trans d) in
      match r with
      | Some r => ret r
      | None =>
          let* td := getT t in
          match t_head td with
          | HVar v => let* w := newVar (w_name v) (img_sort d (w_sort v)) in tVar w
          | HOp o =>
              let* ks := subsOf td in
              let* ks := mapM (imgTerm_ n d s) ks in
              let* o := imgOp d o in
              mkT s o ks
          end
      end
  end.
Definition imgTerm (d : ViewData) (s : ModData) (t : TermId) : M TermId :=
  gassed (fun n => imgTerm_ n d s t).

(** The image of a module, with the operations that are mapped to terms
    removed. *)
Definition imgModule (v : ViewId) (m : ModId) : M ModId :=
  let* d := getView v in
  let* x := getMod m in
  let f := img_sort d in
  let* r := newMod (m_ty x) (m_name x) in
  iterM (fun so => addSort r (f so)) (m_sorts x) ;;
  let* subs := foldM (fun subs '(p, l) => foldM (fun subs c =>
    match sub_add subs (f p) (f c) with
    | Some s => ret s
    | None => fail ESig (cat ["contradiction subsort: "; s_name p; " and "; s_name p])
    end) subs l) [] (m_subs x) in
  modMod r (set_m_subs subs) ;;
  iterM (fun y => let* w := newVar (w_name y) (f (w_sort y)) in addVar r w) (m_vars x) ;;
  iterM (fun o =>
    let* gone := anyM (fun '(l, _) => topIs l (o_key o)) (v_trans d) in
    if (gone : bool) then ret tt else
    let* o := imgOp d o in
    let* s := getMod r in
    when (negb (has_op s o)) (addOp r o)) (m_ops x) ;;
  let* s := getMod r in
  iterM (fun e => let* e := eqn_mapM (imgTerm d s) e in pushEqnNew r e) (m_eqs x) ;;
  iterM (fun e => let* e := eqn_mapM (imgTerm d s) e in pushGeneral r e) (m_geqs x) ;;
  modMod r (set_m_qid (option_map (map f) (m_qid x))) ;;
  ret r.

(** Copy all maps of a view into another one, changed by the functions. *)
Definition copyMaps (quiet : bool) (d : ViewData) (r : ViewId) (fs gs : Srt -> Srt)
    (fo go : Op -> M Op) (ft gt : TermId -> M TermId) : M unit :=
  iterM (fun '(a, b) => addSortMap r (fs a) (gs b)) (v_sortMap d) ;;
  iterM (fun '(a, b) =>
    let* a := fo a in
    let* b := go b in
    if quiet then attempt (addOpMap r a b) else addOpMap r a b) (v_opMap d) ;;
  iterM (fun '(a, b) => let* a := ft a in let* b := gt b in addTrans r a b) (v_trans d).

(** Java's [getImage(View)]: apply the view [v] to both sides of [w]. *)
Definition imgView (v w : ViewId) : M ViewId :=
  let* d := getView v in
  let* e := getView w in
  let* ns := imgModule v (v_source e) in
  let* nt := imgModule v (v_target e) in
  let* r := newView "" ns nt in
  let* ss := getMod ns in
  let* st := getMod nt in
  copyMaps false e r (img_sort d) (img_sort d) (imgOp d) (imgOp d) (imgTerm d ss) (imgTerm d st) ;;
  ret r.

(** Annotate the source, and the target when [flag] is given. *)
Definition addNotation (v : ViewId) (n : string) (flag : option string) (env : Env) : M ViewId :=
  let* d := getView v in
  let* src := annotateModule (v_source d) n env in
  let* tgt := match flag with
              | Some f => annotateModule (v_target d) f env | None => ret (v_target d) end in
  let* r := newView (v_name d) src tgt in
  let* sm := getMod (v_smodule d) in
  let fs := s_annotate n env in
  iterM (fun x => let* y := reSort x (fs (w_sort x)) in addViewVar r y) (m_vars sm) ;;
  copyMaps true d r fs (match flag with Some k => s_annotate k env | None => id end)
    (op_annotate n env) (match flag with Some k => op_annotate k env | None => ret end)
    (mapT sm (op_annotate n env) fs) ret ;;
  ret r.

(** The same view with another name. *)
Definition renameView (v : ViewId) (name : string) : M ViewId :=
  let* d := getView v in allocView (set_v_name name d).

Definition aliasModuleName (v : ViewId) (n : string) : M ViewId :=
  let* d := getView v in
  let* sn := modName (v_source d) in
  let* tn := modName (v_target d) in
  let nn := atom_of n [sn] in
  let* ns := changeModuleName (v_source d) sn nn nn in
  let* nt := changeModuleName (v_target d) tn nn nn in
  let* r := newView "" ns nt in
  let* ss := getMod ns in
  let* st := getMod nt in
  copyMaps false d r (s_ch sn nn) (s_ch tn nn) (op_ch sn nn) (op_ch tn nn)
    (mapT ss (op_ch sn nn) (s_ch sn nn)) (mapT st (op_ch tn nn) (s_ch tn nn)) ;;
  ret r.

(** First [v], then [w]. *)
Definition composeViews (v w : ViewId) : M ViewId :=
  let* d := getView v in
  let* e := getView w in
  let* tn := modName (v_target d) in
  let* en := modName (v_source e) in
  if negb (nm_eqb tn en) then
    fail EView (cat ["can not make composition of the views: "; nm_str tn; " with "; nm_str en]) else
  let* sn := modName (v_source d) in
  let* etn := modName (v_target e) in
  let wn := if sempty (v_name e) then nm_str etn else v_name e in
  (* the annotations of parameters do not count *)
  let bare m := if is_annot m then hd m (nm_subs m) else m in
  let name :=
    if sempty (v_name d) then wn
    else if String.eqb (v_name d) (nm_str tn) && nm_eqb (bare sn) (bare tn)
    then (if nm_eqb sn tn then v_name e else wn)
    else if sempty (v_name e) then v_name d
    else cat [v_name d; " * "; v_name e] in
  let* r := newView name (v_source d) (v_target e) in
  iterM (fun '(a, b) =>
    match sort_of e b with
    | Some c => addSortMap r a c
    | None => fail EView ("no mapping for " ^^ s_name b)
    end) (v_sortMap d) ;;
  let* rd := getView r in
  let* sm := getMod (v_smodule rd) in
  iterM (fun '(a, b) =>
    match op_of e b with
    | Some c => addOpMap r a c
    | None =>
        (* the operation is mapped to a term *)
        if o_const a then
          let* x := mk0 a [] in
          let* y := mk0 b [] in
          let* y := imgTerm e sm y in
          addTrans r x y
        else fail EView ("no mapping for " ^^ o_name b)
    end) (v_opMap d) ;;
  iterM (fun '(a, b) => let* b := imgTerm e sm b in addTrans r a b) (v_trans d) ;;
  ret r.

(** Java's [Module.getView(from, to)]: for two views with one source, the
    view from the target of the first to the target of the second. *)
Definition viewBetween (v w : ViewId) : M ViewId :=
  let* d := getView v in
  let* e := getView w in
  let* dn := modName (v_target d) in
  let* tn := modName (v_target e) in
  let* r := newView (nm_str tn) (v_target d) (v_target e) in
  let* src := getMod (v_source d) in
  let bad := fail EView (cat ["failed to create a view from "; nm_str dn; " to "; nm_str tn]) in
  iterM (fun a =>
    match sort_of d a, sort_of e a with
    | Some x, Some y => addSortMap r x y
    | _, _ => bad
    end) (m_sorts src) ;;
  let* tgt := getMod (v_target e) in
  iterM (fun o =>
    match op_of d o, op_of e o with
    | None, _ => bad
    | Some x, Some y => addOpMap r x y
    | Some x, None =>
        if negb (o_const o) then bad else
        let* t := tryOpt (let* t := mk0 o [] in imgTerm e tgt t) in
        match t with
        | Some t => let* x := mk0 x [] in addTrans r x t
        | None => ret tt
        end
    end) (m_ops src) ;;
  ret r.

Fixpoint viewStr_ (n : nat) (v : ViewId) : M string :=
  let* d := getView v in
  let* sn := modName (v_source d) in
  let* tn := modName (v_target d) in
  let sn := nm_str sn in
  let tn := nm_str tn in
  let head := if v_morphism d then "   morph " else "   view " in
  let title :=
    if 80 <? slen sn + slen tn + slen (v_name d) + 12 then
      cat [head; v_name d; nl; "         from "; sn; nl; "         to "; tn]
    else if sempty (v_name d) then cat [head; "from "; sn; " to "; tn]
    else cat [head; v_name d; " from "; sn; " to "; tn] in
  let* nested :=
    match n with
    | 0 => ret ""
    | S n =>
        if negb (is_nil (v_views d)) && v_morphism d then
          let* l := mapM (viewStr_ n) (v_views d) in
          let ls := flat_map (tokenize_by (fun c => code c =? 10)) l in
          ret (cat (["      [ "; nl] ++ map (fun l => cat ["      "; l; nl]) ls ++ ["      ]"; nl]))
        else ret ""
    end in
  let op_line a b := cat ["      op "; a; " to "; b; " ."; nl] in
  let term_lines := mapM (fun '(a, b) => let* a := strT a in let* b := strT b in ret (op_line a b)) in
  let* body :=
    if is_nil (v_recSorts d) && is_nil (v_recOps d) && is_nil (v_recTerms d) then
      let* sm := getMod (v_smodule d) in
      let vars := map (fun v => cat ["      var "; w_name v; " : "; s_name (w_sort v); "."; nl]) (m_vars sm) in
      let sorts := map (fun '(a, b) =>
        if s_sys a && srt_eqb a b then ""
        else cat ["      "; sort_text a; " to "; sort_text b; " ."; nl]) (v_sortMap d) in
      let* ops := mapM (fun '(a, b) =>
        let* same := if op_eqb a b then is_sys_op a else ret false in
        ret (if (same : bool) then "" else op_line (o_name a) (o_name b))) (v_opMap d) in
      let* terms := term_lines (v_trans d) in
      ret (vars ++ sorts ++ ops ++ terms)
    else
      let* ss := getMod (v_source d) in
      let* st := getMod (v_target d) in
      let sorts := map (fun '(a, b) =>
        cat ["      sort "; sort_str ss a; " to "; sort_str st b; " ."; nl]) (v_recSorts d) in
      let ops := map (fun '(a, b) => op_line (o_name a) (o_name b)) (v_recOps d) in
      let* terms := term_lines (v_recTerms d) in
      ret (sorts ++ ops ++ terms) in
  ret (cat ([title; " is "; nl; nested] ++ body ++ ["   endv"; nl])).
Definition viewStr : ViewId -> M string := viewStr_ 20.

(** Remember the map as it was given. *)
Definition recordView (v : ViewId) : M unit :=
  modView v (fun d => set_v_recSorts (v_sortMap d) (set_v_recOps (v_opMap d) (set_v_recTerms (v_trans d) d))).

(** The view that is found by names alone. *)
Definition viewFor (m param : ModId) : M (option ViewId) :=
  let* n := modName m in
  let* v := newView (nm_str n) param m in
  let* ok := succeeds (validate v) in
  ret (if (ok : bool) then Some v else None).

Definition viewArg (v : ViewId) : M MArg :=
  let* d := getView v in
  let* a := modName (v_source d) in
  let* b := modName (v_target d) in
  ret (AView (v_name d) v a b).

(** The view of an argument; a changed name gives a copy. *)
Definition argView (a : MArg) : M ViewId :=
  match a with
  | AView n i _ _ =>
      let* d := getView i in if String.eqb (v_name d) n then ret i else renameView i n
  | AMod _ => fail EMod "system error"
  end.

(** * Instances *)

Definition Bindings := list (MName * ModId).

Definition envOf (b : Bindings) : M Env :=
  mapM (fun '(n, m) => let* d := getMod m in ret (n, m_ty d)) b.

(** Bindings that grow while modules are worked out, by number. *)
Definition EnvId := nat.
Definition newEnv (b : Bindings) : M EnvId :=
  fun s => Ok (arr_size (s_envs s)) (upd_s_envs (fun l => arr_push l b) s).
Definition envGet (e : EnvId) (n : MName) : M (option ModId) :=
  gets (fun s => lookupP nm_eqb (arr_getd (s_envs s) e) n).
Definition envPut (e : EnvId) (n : MName) (m : ModId) : M unit :=
  modify (upd_s_envs (fun a => arr_modify a e (fun b => putP nm_eqb b n m))).

Definition setView (m : ModId) (v : ViewId) : M unit := modMod m (set_m_view (Some v)).

Fixpoint normalizeT_ (n : nat) (s : ModData) (t : TermId) : M TermId :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar v =>
          if has_sort s (w_sort v) then ret t else
          match sort_named s (s_name (w_sort v)) with
          | [x] => let* w := newVar (w_name v) x in tVar w
          | _ => fail ETerm ("var " ^^ w_name v)
          end
      | HOp o =>
          let* o :=
            if has_op s o then ret o else
            match ops_named s (o_name o) with
            | [x] => ret x
            | _ => let* x := opFullStr o in fail ETerm x
            end in
          let* ks := subsOf d in
          let* ks := mapM (normalizeT_ n s) ks in
          mkT s o ks
      end
  end.
(** Use the operations of the module, found by name if needed. *)
Definition normalizeT (s : ModData) (t : TermId) : M TermId := gassed (fun n => normalizeT_ n s t).

(** A name that stands for a view was given. *)
Definition proper_name (n : string) : bool := negb (sempty n) && negb (shas n ":").

Section Instances.
  (** Evaluate a module name in changed bindings; see [getModuleF]. *)
  Variable getModule : MName -> EnvId -> Bindings -> M (ModId * ViewId).

  (** Java's [instanceBy]: instantiate the first group of parameters by the
      modules [mods], whose properties hold the views; [nots] are their own
      annotations. *)
  Definition instanceBy1 (m : ModId) (mods : list ModId) (nots : list (option string)) (env : Env)
      : M ModId :=
    let* me := getMod m in
    let* args := mapM (fun x =>
      let* d := getMod x in
      match m_view d with Some v => viewArg v | None => ret (AMod (m_name d)) end) mods in
    let resName := nm_inst (m_name me) args in
    let* result := newMod (m_ty me) resName in
    importModule result m ;;
    let count := length mods in
    let* levels :=
      match m_levels me with
      | None => fail EMod (nm_str (m_name me) ^^ " is not parameterized")
      | Some l =>
          if is_nil l || negb (count =? l!!0) then
            fail EMod (cat ["expect "; show_nat l!!0; " parameters when instantiate "; nm_str (m_name me)])
          else ret l
      end in
    let params := combine mods (combine (m_paraNames me) (m_paraMods me)) in
    iterM (fun '(x, (_, p)) =>
      let* b := isParameterized p in when (negb b) (importModule result x)) params ;;
    let* (result, parts) :=
      match m_bindings me with
      | None => ret (result, [])
      | Some b =>
          let* (newenv, oldenv) := foldM (fun '(newenv, oldenv) '(x, (pn, p)) =>
            let* pd := getMod p in
            let* pb := isParameterized p in
            let* xb := isParameterized x in
            when (pb && negb xb) (
              let* xn := modName x in
              fail EMod (cat [nm_str xn; " can not be used to instanciate the parameter "; nm_str (m_name pd)])) ;;
            let nn := annotate (m_name pd) pn in
            let* tmp := changeModuleName p (m_name pd) nn nn in
            let* tmp := foldM (fun tmp z =>
              let* n := modName tmp in changeModuleName p z (annotate z pn) n) tmp (m_protects pd) in
            ret (newenv ++ [(atom pn, x)], oldenv ++ [(atom pn, tmp)])) (b, b) params in
          let* envs := newEnv newenv in
          modRec (upd_c_instDepth S) ;;
          let* p := foldM (fun '(result, pviews, parts) mn =>
            let* (tmp, v) := getModule mn envs oldenv in
            let* v := foldM (fun v w => imgView w v) v pviews in
            let* result := imgModule v result in
            importModule result tmp ;;
            ret (result, pviews ++ [v], parts ++ [(mn, (v, tmp))])) (result, [], []) (m_protects me) in
          modRec (upd_c_instDepth Nat.pred) ;;
          let '(result, _, parts) := p in
          ret (result, parts)
      end in
    let* result := foldM (fun result '((x, (pn, p)), nota) =>
      let* pd := getMod p in
      let* xd := getMod x in
      when (m_ty pd <? m_ty xd)
        (fail EMod (cat ["can't instanciate "; nm_str (m_name me); " because "; nm_str (m_name xd);
                         " is more general than "; nm_str (m_name pd)])) ;;
      let* v :=
        match m_view xd with
        | Some v => ret v
        | None =>
            let* v := viewFor x p in
            match v with
            | Some v => ret v
            | None => fail EMod (cat [nm_str (m_name xd); " is not an instance of "; nm_str (m_name pd)])
            end
        end in
      let* vd := getView v in
      let named := is_some (m_view xd) && proper_name (v_name vd) in
      let* pb := isParameterized p in
      if (pb : bool) then ret result else
      let* v := addNotation v pn nota env in
      let* result := imgModule v result in
      let* bi := if is_none nota then isBuiltIn x else ret false in
      let* rd := getMod result in
      when (bi && negb (memb nm_eqb (m_name xd) (m_protects rd)))
        (modMod result (upd_m_protects (fun l => l ++ [m_name xd]))) ;;
      let tmpName := annotate (m_name pd) pn in
      let* new := if named then ret (atom (v_name vd))
                  else let* a := viewArg v in ret (with_view (m_name xd) a) in
      let* rn := modName result in
      changeModuleName result tmpName new rn) result (combine params nots) in
    let* result := changeAbsModuleName result (m_name me) resName resName in
    when (1 <? length levels) (
      (* keep the remaining groups of parameters *)
      iterM (fun '(pn, pm) =>
        let* pm := foldM (fun pm '(x, (pj, _)) =>
          let* pmd := getMod pm in
          let* xd := getMod x in
          match (if has_annotation pmd pj then m_view xd else None) with
          | None => ret pm
          | Some v =>
              let* vd := getView v in
              let* v := addNotation v pj None env in
              let* d := getView v in
              let* tn := modName (v_target d) in
              let* sn := modName (v_source d) in
              let* pm := cloneMod pm in
              importModule pm (v_target d) ;;
              let* pm := imgModule v pm in
              let* a := viewArg v in
              let tname := with_view (if proper_name (v_name vd) then atom (v_name vd) else tn) a in
              let* n := modName pm in
              changeModuleName pm sn tn (ch sn tname n)
          end) pm params in
        modMod result (fun s => upd_m_paraNames (fun l => l ++ [pn]) (upd_m_paraMods (fun l => l ++ [pm]) s)))
        (skipn levels!!0 (combine (m_paraNames me) (m_paraMods me))) ;;
      modMod result (set_m_levels (Some (map (fun l => l - levels!!0) (tl levels))))) ;;
    modRec (fun r =>
      if negb (c_on r) || (0 <? c_quiet r) then r else
      upd_c_insts (cons (mkInst (c_instDepth r) m result (m_paraNames me) mods parts)) r) ;;
    ret result.

  Definition instanceByF (m : ModId) (mods : list ModId) (nots : list (option string)) (env : Env)
      : M ModId :=
    let* c := cloneMod m in
    let* d := getMod m in
    let* c := foldM (fun c n =>
      let* clash := anyM (fun x => let* s := getMod x in ret (has_annotation s n)) mods in
      if (clash : bool) then let* u := newUid in changeParameterName c n ("M" ^^ show_nat u)
      else ret c) c (firstn (length mods) (m_paraNames d)) in
    instanceBy1 c mods nots env.

  Definition getInstance (main : MName) (args : list MArg) (newenv : EnvId) (oldenv : Bindings)
      : M (ModId * ViewId) :=
    let key := if is_annot main then atom (odflt "" (atom_str main)) else main in
    let* nm := envGet newenv key in
    match nm, lookupP nm_eqb oldenv key with
    | Some newM, Some oldM =>
        let* oldName := modName oldM in
        let* newName := modName newM in
        let* nmd := getMod newM in
        let* mv0 :=
          match m_view nmd with
          | None => let* v := newView "" oldM newM in validate v ;; ret v
          | Some v =>
              let* vd := getView v in
              let* sn := modName (v_source vd) in
              if nm_eqb sn oldName then ret v
              else let* (_, w) := getModule oldName newenv oldenv in ret w
          end in
        let* env := envOf oldenv in
        let* mv := if is_annot main then
                     let* v := addNotation mv0 (nm_str key) None env in renameView v ""
                   else ret mv0 in
        let* l := mapM (fun '(i, arg) =>
          let* ov := argView arg in
          validate ov ;;
          let* od := getView ov in
          let om := v_target od in
          let* omn := modName om in
          let* (nm, nv) := getModule omn newenv oldenv in
          let* nm := cloneMod nm in
          let* plain := renameView nv "" in
          let* nv := composeViews ov nv in
          let* a := getMod oldM in
          let* b := getMod newM in
          let* (nm, nv) :=
            match nth_error (m_paraMods a) i, nth_error (m_paraMods b) i with
            | Some p, Some q =>
                let* pn := modName p in
                let* qn := modName q in
                if nm_eqb pn qn then ret (nm, nv) else
                (* the parameter itself has changed, by an earlier group of arguments *)
                let* (_, w) := getModule pn newenv oldenv in
                let* nv := viewBetween w nv in
                let* nd := getView nv in
                let* nm := cloneMod (v_source nd) in
                ret (nm, nv)
            | _, _ => ret (nm, nv)
            end in
          setView nm nv ;;
          (* the old argument needs its view as well *)
          let* om := cloneMod om in
          setView om ov ;;
          ret (plain, ((om, ov), (nm, nv)))) (zipi args) in
        let views := map fst l in
        let olds := map (fun x => fst (snd x)) l in
        let news := map (fun x => snd (snd x)) l in
        let none := repeat None (length args) in
        let* newR := instanceByF newM (map fst news) none env in
        modRec (upd_c_quiet S) ;;
        let* oldR := instanceByF oldM (map fst olds) none env in
        modRec (upd_c_quiet Nat.pred) ;;
        let* r := newView "" oldR newR in
        iterM (fun v =>
          let* d := getView v in
          iterM (fun '(a, b) => addSortMap r a b) (v_sortMap d) ;;
          iterM (fun '(a, b) => addOpMap r a b) (v_opMap d) ;;
          iterM (fun '(a, b) => addTrans r a b) (v_trans d)) views ;;
        let* oldRN := modName oldR in
        let* newRN := modName newR in
        let* sOld := getMod oldR in
        let* sNew := getMod newR in
        let* od := getMod oldM in
        let* nd := getMod newM in
        let annotated names (l : list (ModId * ViewId)) := mapM (fun '(n, (_, v)) =>
          let* w := addNotation v n None env in getView w) (combine names l) in
        let* ovs := annotated (m_paraNames od) olds in
        let* nvs := annotated (m_paraNames nd) news in
        let* md := getView mv in
        let restNames (m r : ModId) : M (list (MName * MName)) :=
          let* d := getMod m in
          let* e := getMod r in
          mapM (fun '((p, n), (q, k)) =>
            let* a := modName p in
            let* b := modName q in
            ret (annotate a n, annotate b k))
            (combine (skipn (length args) (combine (m_paraMods d) (m_paraNames d)))
                     (combine (m_paraMods e) (m_paraNames e))) in
        let imgs vs s := fold_left (fun s v => img_sort v s) vs s in
        iterM (fun '(a, b) =>
          if is_annot (s_mod a) then
            match sort_named sOld (s_name a), sort_named sNew (s_name b) with
            | [x], [y] => addSortMap r x y
            | _, _ => ret tt
            end
          else addSortMap r (s_ch oldName oldRN (imgs ovs a)) (s_ch newName newRN (imgs nvs b)))
          (v_sortMap md) ;;
        iterM (fun '(a, b) =>
          if is_annot (o_mod a) then
            match ops_named sOld (o_name a), ops_named sNew (o_name b) with
            | [x], [y] => addOpMap r x y
            | _, _ => ret tt
            end
          else
            let* a := foldM (fun a v => imgOp v a) a ovs in
            let* b := foldM (fun b v => imgOp v b) b nvs in
            let* a := op_ch oldName oldRN a in
            let* b := op_ch newName newRN b in
            (* the groups of parameters that remain have changed names *)
            let* more := isParameterized oldR in
            let* (a, b) :=
              if (more : bool) then
                let* l := restNames oldM oldR in
                let* a := foldM (fun a '(x, y) => op_ch x y a) a l in
                let* l := restNames newM newR in
                let* b := foldM (fun b '(x, y) => op_ch x y b) b l in
                ret (a, b)
              else ret (a, b) in
            addOpMap r a b) (v_opMap md) ;;
        iterM (fun '(a, b) =>
          let* a := foldM (fun a v => imgTerm v sOld a) a ovs in
          let* b := foldM (fun b v => imgTerm v sOld b) b nvs in
          let* a := mapT sOld (op_ch oldName oldRN) (s_ch oldName oldRN) a in
          let* b := mapT sNew (op_ch newName newRN) (s_ch newName newRN) b in
          let* a := normalizeT sOld a in
          let* b := normalizeT sNew b in
          addTrans r a b) (v_trans md) ;;
        iterM (fun '(x, y) =>
          match sort_named sOld (s_name (w_sort x)), sort_named sNew (s_name (w_sort y)) with
          | [a], [b] =>
              let* x := newVar (w_name x) a in
              let* y := newVar (w_name y) b in
              modView r (upd_v_varMap (fun l => l ++ [(x, y)]))
          | [_], _ => fail EMod (w_name y)
          | _, _ => fail EMod (w_name x)
          end) (v_varMap md) ;;
        validate r ;;
        setView newR r ;;
        ret (newR, r)
    | _, _ => fail EMod ("unknown module " ^^ nm_str main)
    end.

  (** Evaluate a module name in changed bindings; also gives the view from
      the module in the old bindings to the one in the new bindings. *)
  Definition getModuleF (mn : MName) (newenv : EnvId) (oldenv : Bindings) : M (ModId * ViewId) :=
    match nm_node mn with
    | Atom a subs =>
        let* found := envGet newenv mn in
        let* found := match found with
                      | Some _ => ret found
                      | None => if is_nil subs then defaultModule a else ret None
                      end in
        match found, subs with
        | Some m, _ =>
            let* v := newView "" m m in
            validate v ;;
            let* c := cloneMod m in
            ret (c, v)
        | None, [] => fail EMod ("unknown module " ^^ nm_str mn)
        | None, n :: _ =>
            let* (m, v) := getModule n newenv oldenv in
            let* v := aliasModuleName v a in
            let* old := modName m in
            let nn := atom_of a [old] in
            let* m := changeModuleName m old nn nn in
            envPut newenv nn m ;;
            let* c := cloneMod m in
            ret (c, v)
        end
    | Annot a name =>
        let* env := envOf oldenv in
        let* (m, tv) := getModule name newenv oldenv in
        let* m := annotateModule m a env in
        let* t := envGet newenv (atom a) in
        let* t := cloneMod (odflt m t) in
        let* td := getMod t in
        let* v := match m_view td with
                  | Some v => ret v
                  | None => let* v := newView "" m t in validate v ;; ret v
                  end in
        let* vd := getView v in
        let* r :=
          if is_atom name then
            let* r := addNotation v a None env in
            modView r (set_v_name (v_name vd)) ;;
            ret r
          else
            let* sn := modName (v_source vd) in
            let* v := if nm_eqb sn name then ret v else composeViews tv v in
            addNotation v a None env in
        setView t r ;;
        ret (t, r)
    | Inst main args => getInstance main args newenv oldenv
    | Sum a b =>
        let* (m1, v1) := getModule a newenv oldenv in
        let* (m2, v2) := getModule b newenv oldenv in
        let* d1 := getMod m1 in
        let* d2 := getMod m2 in
        let* m := newMod (Nat.max (m_ty d1) (m_ty d2)) (nm_sum a b) in
        protectedImport m m1 ;;
        protectedImport m m2 ;;
        let* r := newView "" m m in
        iterM (fun v =>
          let* d := getView v in
          modView r (fun x => upd_v_sortMap (fun l => l ++ v_sortMap d)
                                (upd_v_opMap (fun l => l ++ v_opMap d) x))) [v1; v2] ;;
        ret (m, r)
    | Ren _ _ => fail EMod (cat ["renamed module "; nm_str mn; " inside of an instance"])
    end.
End Instances.

Fixpoint getModule_ (n : nat) (mn : MName) (newenv : EnvId) (oldenv : Bindings) : M (ModId * ViewId) :=
  match n with 0 => out_of_gas | S n => getModuleF (getModule_ n) mn newenv oldenv end.
Definition instanceBy (m : ModId) (mods : list ModId) (nots : list (option string)) (env : Env) : M ModId :=
  gassed (fun n => instanceByF (getModule_ n) m mods nots env).

(** Java's [View.instanceBy]: a view between parameterized modules,
    instantiated. *)
Definition instanceView (v : ViewId) (mods : list ModId) (nots : list (option string)) (env : Env)
    : M ViewId :=
  let* d := getView v in
  match v_main d with
  | None => fail EView "the view has no parameters"
  | Some main =>
      let* md := getMod main in
      if negb (length mods =? length (m_paraMods md)) then
        fail EView (cat ["expect "; show_nat (length (m_paraMods md)); " parameters"]) else
      let* names := mapM (fun '(x, nota) =>
        match nota with
        | Some n => ret (atom n)
        | None =>
            let* xd := getMod x in
            let* w := match m_view xd with Some w => ret w | None => fail EView "null" end in
            let* wd := getView w in
            let* a := viewArg w in
            ret (with_view (atom (v_name wd)) a)
        end) (combine mods nots) in
      let* ns := cloneMod (v_source d) in
      let* nt := cloneMod (v_target d) in
      let* (p, steps) := foldM (fun '((ns, nt), steps) '((x, nota), ((p, pn), name)) =>
        let* xd := getMod x in
        let* ppn := modName p in
        let* w :=
          match m_view xd with
          | Some w => ret w
          | None =>
              let* w := viewFor x p in
              match w with
              | Some w => ret w
              | None => fail EView (cat [nm_str (m_name xd); " is not an instance of "; nm_str ppn])
              end
          end in
        let* w := addNotation w pn nota env in
        let* wd := getView w in
        let* ns := imgModule w ns in
        let* nt := imgModule w nt in
        let tmp := annotate ppn pn in
        let change m := let* n := modName m in changeModuleName m tmp name (ch tmp name n) in
        let* ns := change ns in
        let* nt := change nt in
        when (is_none nota) (importModule ns x ;; importModule nt x) ;;
        ret ((ns, nt), steps ++ [(wd, (tmp, name))])) ((ns, nt), [])
        (combine (combine mods nots) (combine (combine (m_paraMods md) (m_paraNames md)) names)) in
      let '(ns, nt) := p in
      let* vns := mapM (fun m =>
        let* x := getMod m in
        match m_view x with Some w => fmap v_name (getView w) | None => ret "" end) mods in
      let* r := newView (cat [v_name d; "["; join ", " vns; "]"]) ns nt in
      let fs s := fold_left (fun s '(w, (a, b)) => s_ch a b (img_sort w s)) steps s in
      let fo o := foldM (fun o '(w, (a, b)) => let* o := imgOp w o in op_ch a b o) o steps in
      let ft m t :=
        let* s := getMod m in
        foldM (fun t '(w, (a, b)) => let* t := imgTerm w s t in mapT s (op_ch a b) (s_ch a b) t) t steps in
      copyMaps false d r fs fs fo fo (ft ns) (ft nt) ;;
      ret r
  end.
