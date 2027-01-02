(** Modules: equations, imports, renaming, printing. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util Names State Signature Term Engine.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** * Adding equations *)

(** Variables that can be replaced by the identity of the operation above. *)
Fixpoint identityVars_ (n : nat) (s : ModData) (acc : list (Var * Op)) (t : TermId)
    : M (list (Var * Op)) :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar _ => ret acc
      | HOp o =>
          let* ks := subsOf d in
          let* a := getAttr o in
          match identity a with
          | Some i =>
              foldM (fun acc k =>
                let* kd := getT k in
                match t_head kd with
                | HVar v =>
                    ret (if (srt_eqb (t_sort kd) (o_res i) || less_sort s (o_res i) (t_sort kd))
                            && is_none (lookupP var_eqb acc v) then acc ++ [(v, i)] else acc)
                | _ => identityVars_ n s acc k
                end) acc (firstn 2 ks)
          | None => foldM (identityVars_ n s) acc ks
          end
      end
  end.

Definition pushEqn (m : ModId) (e : Equation) : M unit := modMod m (upd_m_eqs (fun l => l ++ [e])).
Definition pushEqnNew (m : ModId) (e : Equation) : M unit :=
  let* s := getMod m in let* b := hasEqn (m_eqs s) e in when (negb b) (pushEqn m e).
Definition pushGeneral (m : ModId) (e : Equation) : M unit :=
  let* s := getMod m in let* b := hasEqn (m_geqs s) e in
  when (negb b) (modMod m (upd_m_geqs (fun l => l ++ [e]))).

(** Identity completion: add the instances of [e] for identity elements,
    reduced, where they say something new. *)
Definition completeEquation (m : ModId) (e : Equation) : M unit :=
  modSt (set_x_turnoff2Eq true) ;;
  let* s := getMod m in
  let* vars := gassed (fun n => identityVars_ n s [] (e_left e)) in
  when (negb (is_nil vars)) (attempt (
    let* known := hasEqn (m_eqs s) e in
    let instantiate (keepOpen : bool) (l : list (Var * Op)) : M (list Equation) :=
      let inst (t : TermId) : M TermId :=
        let* t := foldM (fun t '(v, i) =>
          let* c := mkT s i [] in substVar (Some s) t v c) t l in
        normalForm m t in
      let* a := inst (e_left e) in
      let* b := inst (e_right e) in
      let* c := omapM inst (e_cond e) in
      let* v := match c with Some c => boolValue c | None => ret 1%Z end in
      let* old := orM (ret known) (orM (eqT a b) (isSubterm a b)) in
      if (old : bool) then ret []
      else if (v =? 1)%Z then let* x := newEqn a b None "" in ret [home_of e x]
      else if keepOpen then let* x := newEqn a b c "" in ret [home_of e x]
      else ret [] in
    let* one := mapM (fun x => instantiate true [x]) vars in
    let* two := if length vars =? 2 then instantiate false vars else ret [] in
    let* three :=
      match vars with
      | [x; y; z] => mapM (instantiate true) [[x; y]; [x; z]; [y; z]; [x; y; z]]
      | _ => ret []
      end in
    iterM (fun x =>
      let* r := strT (e_right x) in
      let* l := strT (e_left x) in
      if has_sub r l then ret tt else
      let* s := getMod m in
      let* b := hasEqn (m_eqs s) x in
      when (negb b) (pushEqn m (set_e_info sysIntro x)))
      (List.concat one ++ two ++ List.concat three))) ;;
  modSt (set_x_turnoff2Eq false).

Definition addEquation (m : ModId) (e : Equation) : M unit :=
  completeEquation m e ;; pushEqnNew m e.

Definition upper (s : string) : string :=
  of_chars (map (fun c => let n := code c in
    if (97 <=? n) && (n <=? 122) then ascii_of_nat (n - 32) else c) (chars s)).

(** Add an operation with the equations for idempotence and identity. *)
Definition addOpEqs (m : ModId) (o : Op) : M unit :=
  addOp m o ;;
  let* s := getMod m in
  let* a := getAttr o in
  let* v := newVar ("..." ^^ upper (s_name (o_res o))) (o_res o) in
  when (a_idem a) (
    let* r := tVar v in
    attempt (let* l := mkT s o [r; r] in let* e := newEqn l r None sysDefault in pushEqn m e)) ;;
  match a_id a with
  | None => ret tt
  | Some i =>
      let side (left : bool) : M unit :=
        let* c := mkT s i [] in
        let* x := tVar v in
        let* l := mkT s o (if left then [c; x] else [x; c]) in
        let* r := tVar v in
        let* e := newEqn l r None sysIntro in
        pushEqn m e in
      attempt (side true ;; side false)
  end.

(** * Imports *)

Definition importModule (m src : ModId) : M unit :=
  let* x := getMod src in
  iterM (addSort m) (m_sorts x) ;;
  addSubsorts m (m_subs x) ;;
  iterM (fun o => let* s := getMod m in when (negb (has_op s o)) (addOp m o)) (m_ops x) ;;
  iterM (pushEqnNew m) (m_eqs x) ;;
  iterM (pushGeneral m) (m_geqs x) ;;
  modMod m (fun s =>
    let s := add_mod_tokens (m_name x) s in
    match m_qid x with
    | Some l => upd_m_qid (fun q => Some (odflt [] q ++ l)) s
    | None => s
    end).

Definition protectedImport (m src : ModId) : M unit :=
  let* n := modName src in modMod m (upd_m_protects (fun l => l ++ [n])) ;; importModule m src.
Definition extendedImport (m src : ModId) : M unit :=
  let* n := modName src in modMod m (upd_m_extends (fun l => l ++ [n])) ;; importModule m src.
Definition usedImport (m src : ModId) : M unit :=
  let* n := modName src in modMod m (upd_m_uses (fun l => l ++ [n])) ;; importModule m src.

(** * Copies with changed names *)

(** A copy of [m] where sorts and operations are changed by [fs] and [fo]. *)
Definition mapModuleWith (subs : SubS -> (Srt -> Srt) -> SubS) (complete : bool)
    (init : ModData -> ModData -> ModData)
    (m : ModId) (name : MName) (fs : Srt -> Srt) (fo : Op -> M Op) : M ModId :=
  let* x := getMod m in
  let* r := newMod (m_ty x) name in
  modMod r (init x) ;;
  iterM (fun so => addSort r (fs so)) (m_sorts x) ;;
  addSubsorts r (subs (m_subs x) fs) ;;
  iterM (fun v => let* w := reSort v (fs (w_sort v)) in addVar r w) (m_vars x) ;;
  iterM (fun o => let* o := fo o in addOp r o) (m_ops x) ;;
  let* s := getMod r in
  iterM (fun e =>
    let* e := eqn_mapM (mapT s fo fs) e in
    if complete then
      let* s := getMod r in
      let* b := hasEqn (m_eqs s) e in when (negb b) (addEquation r e)
    else pushEqnNew r e) (m_eqs x) ;;
  iterM (fun e => let* e := eqn_mapM (mapT s fo fs) e in pushGeneral r e) (m_geqs x) ;;
  modMod r (set_m_qid (option_map (map fs) (m_qid x))) ;;
  ret r.
Definition mapModule := mapModuleWith sub_map false.

Definition with_params (x s : ModData) : ModData :=
  set_m_paraMods (m_paraMods x) (set_m_paraNames (m_paraNames x) (set_m_levels (m_levels x) s)).
Definition with_bindings (x s : ModData) : ModData := set_m_bindings (m_bindings x) (with_params x s).

Definition annotateModule (m : ModId) (n : string) (env : Env) : M ModId :=
  let* x := getMod m in
  if is_annot (m_name x) then cloneMod m else
  let* r := mapModuleWith sub_map_add true (fun x s => set_m_protects (m_protects x) (with_bindings x s))
              m (annotate (m_name x) n) (s_annotate n env) (op_annotate n env) in
  modMod r (set_m_qid None) ;;
  ret r.

Definition changeModuleName (m : ModId) (a b name : MName) : M ModId :=
  mapModule with_bindings m name (s_ch a b) (op_ch a b).

Definition changeAbsModuleName (m : ModId) (a b name : MName) : M ModId :=
  mapModule (fun x s =>
      set_m_paraMods (m_paraMods x) (set_m_paraNames (m_paraNames x)
        (set_m_protects (map (fun n => ch_abs n a b) (m_protects x)) s)))
    m name (s_ch_abs a b) (op_ch_abs a b).

Definition changeParameterName (m : ModId) (a b : string) : M ModId :=
  let* n := modName m in
  mapModule (fun x s =>
      upd_m_paraNames (map (fun n => if String.eqb n a then b else n)) (with_params x s))
    m n (s_ch_param a b) (op_ch_param a b).

(** Rename one sort. *)
Definition changeSort (m : ModId) (name : MName) (a b : Srt) : M ModId :=
  let* x := getMod m in
  if negb (has_sort x a) then ret m else
  let* r := mapModuleWith sub_map_add false with_params m name
              (fun s => if srt_eqb s a then b else s) (op_ch_sort a b) in
  (* as in the original, all equations are listed again as general ones *)
  modMod r (fun s => set_m_geqs (m_eqs s) s) ;;
  ret r.

(** Rename one operation. *)
Definition replaceOperation (m : ModId) (name : MName) (a b : Op) : M ModId :=
  let* x := getMod m in
  if negb (has_op x a) then ret m else
  let* r := newMod (m_ty x) name in
  modMod r (with_params x) ;;
  iterM (addSort r) (m_sorts x) ;;
  addSubsorts r (m_subs x) ;;
  iterM (addVar r) (m_vars x) ;;
  iterM (fun o => if op_eqb o a then addOp r b else let* n := copy_with a b o in addOp r n) (m_ops x) ;;
  iterM (fun e => let* e := eqn_mapM (chOpT x a b) e in pushEqnNew r e) (m_eqs x) ;;
  iterM (fun e => let* e := eqn_mapM (chOpT x a b) e in pushGeneral r e) (m_geqs x) ;;
  modMod r (set_m_qid (m_qid x)) ;;
  ret r.

Definition has_annotation (s : ModData) (n : string) : bool :=
  existsb (fun x => has_notation n (s_mod x)) (m_sorts s) ||
  existsb (fun o => has_notation n (o_mod o)) (m_ops s).

Definition isParameterized (m : ModId) : M bool :=
  let* s := getMod m in ret (negb (is_nil (m_paraNames s))).

(** The parameter [name :: module]. *)
Definition addParameter (m : ModId) (name : string) (p : ModId) (env : Env) : M unit :=
  let* s := getMod m in
  if smem name (m_paraNames s) then fail EMod ("repeated module name " ^^ name)
  else if nm_eqb (m_name s) (atom name) then
    fail EMod "parameter name can't be same as the module name"
  else
    modMod m (fun s => upd_m_paraNames (fun l => l ++ [name]) (upd_m_paraMods (fun l => l ++ [p]) s)) ;;
    let* b := isParameterized p in
    when (negb b) (let* a := annotateModule p name env in importModule m a) ;;
    modMod m (fun s => set_m_params (length (m_sorts s)) s).

(** * Printing *)

Definition builtinNames : list string :=
  ["TRUTH-VALUE"; "TRUTH"; "IDENTICAL"; "BOOL"; "QID"; "NZNAT"; "NAT"; "INT"; "FLOAT"].

Definition isBuiltIn (m : ModId) : M bool :=
  let* s := getMod m in
  let sys e := String.eqb (e_info e) sysDefault in
  if forallb s_sys (m_sorts s) && forallb sys (m_eqs s) && forallb sys (m_geqs s)
     && is_atom (m_name s) && smem (nm_str (m_name s)) builtinNames
  then allM is_sys_op (m_ops s) else ret false.

Definition subsort_lines (s : ModData) : list string :=
  flat_map (fun '(p, v) =>
    let line sp l := [cat ["subsorts "; join " " (map (sort_str s) l); sp; "< "; sort_str s p; " ."]] in
    if s_sys p then
      let l := filter (fun x => negb (s_sys x)) v in
      if String.eqb (s_name p) "Universal" || is_nil l then [] else line "  " l
    else
      let l := filter (fun x => negb (existsb (fun y => negb (srt_eqb y x) && less_sort s x y) v)) v in
      if is_nil l then [] else line " " l) (m_subs s).

Definition lines (l : list string) : string := cat (map (fun x => x ^^ nl) l).

Definition builtinText (n : string) : string :=
  if String.eqb n "TRUTH-VALUE" then lines
    ["dth TRUTH-VALUE is"; "   sort Bool ."; "   op true : -> Bool  ."; "   op false : -> Bool ."; "end"]
  else if String.eqb n "TRUTH" then lines
    ["dth TRUTH is";
     "   protecting TRUTH-VALUE .";
     "   sort Universal .";
     "   subsorts Bool < Universal";
     "   vars X Y : Universal .";
     "   var B : Bool .";
     "   ops true false : -> Bool .";
     "   op _ == _ : Universal Universal -> Bool .";
     "   op _ =/= _ : Universal Universal -> Bool .";
     "   op if _ then _ else _ fi : Bool Universal Universal -> Universal .";
     "   eq X == X = true .";
     "   eq if true then X else Y fi = X .";
     "   eq if false then X else Y fi = Y .";
     "   eq if B then X else X fi = X .";
     "end"]
  else if String.eqb n "BOOL" then lines
    ["dth BOOL is";
     "   protecting TRUTH .";
     "   op _ and _ : Bool Bool -> Bool [assoc comm prec 20] .";
     "   op _ or _ : Bool Bool -> Bool [assoc comm prec 30] .";
     "   op _ xor _ : Bool Bool -> Bool [assoc comm ] .";
     "   op _ implies _ : Bool Bool -> Bool  .";
     "   op not _ : Bool -> Bool [prec 10] .";
     "   eq not true = false .";
     "   eq not false = true .";
     "   eq true and B = B .";
     "   eq false and B = false .";
     "   eq true or B = true .";
     "   eq false or B = B .";
     "   eq B1 implies B2 = (not B1) or B2 .";
     "end"]
  else lines ["dth QID is"; "   protecting BOOL ."; "   sort Id ."; "end"].

Definition moduleStr (m : ModId) : M string :=
  let* s := getMod m in
  let* all := isBuiltIn m in
  let name := nm_str (m_name s) in
  if all && smem name ["TRUTH-VALUE"; "TRUTH"; "BOOL"; "QID"] then ret (builtinText name) else
  let* params :=
    match m_levels s with
    | None | Some [] => ret ""
    | Some lv =>
        let fix skip (i : nat) (lv : list nat) (last : option nat) :=
          match lv with
          | l :: lv' => if l <=? i then skip i lv' (Some l) else last
          | [] => last
          end in
        let* l := mapM (fun '(i, (n, p)) =>
          let* pn := modName p in
          let sep := if i =? 0 then ""
                     else match skip i lv None with
                          | Some l => if i =? l then " ] [ " else ", "
                          | None => ", "
                          end in
          ret (cat [sep; n; " :: "; nm_str pn])) (zipi (combine (m_paraNames s) (m_paraMods s))) in
        ret (cat ([" [ "] ++ l ++ [" ]"]))
    end in
  let imports := cat (map (fun '(k, l) =>
    if is_nil l then "" else cat ["   "; k; " "; join " " (map nm_str l); " ."; nl])
    [("protecting", m_protects s); ("extending", m_extends s); ("including", m_uses s)]) in
  let own := filter (fun x => all || negb (s_sys x)) (m_sorts s) in
  let sorts :=
    match own with
    | [] => ""
    | [x] => cat ["   sort "; sort_str s x; "  ."; nl]
    | _ => cat ["   sorts "; join " " (map (sort_str s) own); "  ."; nl]
    end in
  let vars := cat (map (fun x =>
    let vs := vars_on s x in
    if is_nil vs then "" else
    cat [if length vs =? 1 then "   var " else "   vars ";
         cat (map (fun v => w_name v ^^ " ") vs); ": "; sort_str s x; " ."; nl]) own) in
  let visible o := if all then ret true else notM (is_sys_op o) in
  (* constants with the same rank and attributes share a line *)
  let* consts := filterM visible (filter o_const (m_ops s)) in
  let* groups := foldM (fun groups o =>
    let* a := getAttr o in
    let* i := findIdxM (fun '(k, _) =>
      let* b := getAttr k in
      ret (srt_eqb (o_res k) (o_res o) && (a_prio b =? a_prio a)%Z)) groups in
    ret (match i with
         | Some i => modify_nth i (fun '(k, l) => (k, l ++ [o])) groups
         | None => groups ++ [(o, [o])]
         end)) [] consts in
  let* cs := mapM (fun '(k, l) =>
    let* t := opStr s k in
    ret (cat [if length l =? 1 then "   op " else "   ops ";
              cat (map (fun o => if shas (o_name o) " " then parens (o_name o) ^^ " "
                                 else o_name o ^^ " ") l);
              sdrop (4 + blen (o_name k)) t; "."; nl])) groups in
  let* ops := filterM visible (filter (fun o => negb (o_const o)) (m_ops s)) in
  let* os := mapM (fun o => let* t := opStr s o in ret (cat ["   "; t; "."; nl])) ops in
  let* es := mapM (fun e =>
    if all || negb (String.eqb (e_info e) sysDefault || String.eqb (e_info e) sysIntro) then
      let* t := eqnStr e in ret (cat ["   "; t; " ."; nl])
    else ret "") (m_eqs s ++ m_geqs s) in
  ret (cat ([if m_ty s =? 1 then "th " else "dth "; name; params; " is "; nl; imports; sorts]
            ++ map (fun l => cat ["   "; l; nl]) (subsort_lines s)
            ++ [vars] ++ cs ++ os ++ es ++ ["end"; nl])).

(** Equations in the order of their numbers: system equations come last. *)
Definition numberedRules (m : ModId) : M (list Equation * list Equation) :=
  let* s := getMod m in
  let* b := isBuiltIn m in
  let sys e := String.eqb (e_info e) sysDefault in
  let user := filter (fun e => negb (sys e)) in
  ret (if (b : bool) then (m_eqs s, [])
       else (user (m_eqs s) ++ user (m_geqs s), filter sys (m_eqs s))).

Definition getRule (m : ModId) (n : nat) : M (option Equation) :=
  let* (a, b) := numberedRules m in
  ret (if n =? 0 then None else nth_error (a ++ b) (n - 1)).

Definition showRules (m : ModId) (all : bool) : M string :=
  let* (a, b) := numberedRules m in
  let* l := mapM (fun '(i, e) =>
    let* t := eqnStr e in
    ret (cat [if is_some (e_name e) then "   " else cat ["   ["; show_nat (S i); "] "]; t; nl]))
    (zipi (if all then a ++ b else a)) in
  ret (cat l).

Definition opFullStr (o : Op) : M string :=
  let* a := getAttr o in
  let srt x := s_name x ^^ "." ^^ nm_str (s_mod x) in
  let flag (b : bool) x := if b then x else "" in
  let r := cat ([ "op "; o_name o; " :"] ++ map (fun x => " " ^^ srt x) (o_args o)
    ++ [" -> "; srt (o_res o); "  [";
        flag (a_assoc a) " assoc"; flag (a_comm a) " comm"; flag (a_idem a) " idem";
        match a_id a with Some i => " idr: " ^^ o_name i | None => "" end;
        flag (negb (a_behavioral a)) "ncong";
        flag (negb (a_prio a =? 2147483647)%Z) (" prec " ^^ show_Z (a_prio a));
        match a_gather a with Some g => cat [" gather("; join ", " g; ")"] | None => "" end;
        match a_strategy a with
        | Some g => cat [" strategy("; join ", " (map show_Z g); ")"] | None => "" end]) in
  ret (if ends "[" r then drop_right 1 r else r ^^ " ] ").
