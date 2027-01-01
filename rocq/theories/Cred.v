(** Behavioral reduction: circular coinductive rewriting. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util Names State Signature Term Engine View.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** Counters for the names of generated variables. *)
Definition VarList := list (string * nat).

(** [o] applied to fresh variables. *)
Definition createTerm (o : Op) (vl : VarList) : M (TermId * VarList) :=
  let* (l, vl) := foldM (fun '(l, vl) s =>
    let k := S (odflt 0 (lookupP String.eqb vl (s_name s))) in
    let* v := newVar (cat ["~sysvar~"; s_name s; "-"; show_nat k]) s in
    let* t := tVar v in
    ret (l ++ [t], putP String.eqb vl (s_name s) k)) ([], vl) (o_args o) in
  let* t := mk0 o l in
  ret (t, vl).

(** Equations [f(x) = x] on hidden sorts give the shape of the elements. *)
Definition hiddenShapes (s : ModData) : M (list (Srt * Equation)) :=
  foldM (fun r e =>
    let* l := getT (e_left e) in
    let* x := getT (e_right e) in
    match t_head x with
    | HVar v =>
        if is_hidden (t_sort l) && is_hidden (t_sort x) && is_none (e_cond e) then
          let* vs := varsOf (e_left e) [] in
          ret (match vs with
               | [w] => if var_eqb w v then putP srt_eqb r (t_sort l) e else r
               | _ => r
               end)
        else ret r
    | _ => ret r
    end) [] (m_eqs s).

(** Quiet reduction to normal form. *)
Definition quietNf (m : ModId) (t : TermId) : M TermId :=
  let* st := getSt in
  modSt (set_x_trace false) ;;
  let* r := normalForm m t in
  modSt (set_x_trace (x_trace st)) ;;
  ret r.

Definition has_opl (l : list Op) (o : Op) : bool := memb op_eqb o l.

(** Collect the methods of a term; false when an operation is not congruent. *)
Fixpoint collectMethods_ (n : nat) (t : TermId) (r : list Op) : M (bool * list Op) :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar _ => ret (true, r)
      | HOp o =>
          let* a := getAttr o in
          if negb (a_behavioral a) then ret (false, r) else
          let* m := is_method o in
          let r := if (m : bool) then addnew op_eqb o r else r in
          let* ks := subsOf d in
          foldM (fun '(ok, r) k => if (ok : bool) then collectMethods_ n k r else ret (false, r)) (true, r) ks
      end
  end.
Definition collectMethods (t : TermId) (r : list Op) : M (bool * list Op) :=
  gassed (fun n => collectMethods_ n t r).

Fixpoint judgeIn_ (n : nat) (c : list Op) (t : TermId) : M bool :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar _ => ret true
      | HOp o =>
          let* sys := is_sys_op o in
          if has_opl c o || sys || String.eqb (o_name o) "eq"
          then let* ks := subsOf d in allM (judgeIn_ n c) ks
          else ret false
      end
  end.
Fixpoint judge_ (n : nat) (c : list Op) (t : TermId) : M bool :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar _ => ret true
      | HOp o =>
          let* a := getAttr o in
          if negb (a_behavioral a) then ret false else
          let* ks := subsOf d in
          allM (if has_opl c o then judgeIn_ n c else judge_ n c) ks
      end
  end.
Definition judge (t : TermId) (c : list Op) : M bool := gassed (fun n => judge_ n c t).

Fixpoint isDirectObservation_ (n : nat) (t : TermId) : M bool :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar _ => ret true
      | HOp o =>
          let* a := getAttr o in
          if negb (a_behavioral a) then ret false else
          let* ks := subsOf d in
          let* v := anyM (fun k =>
            let* dk := getT k in
            ret (match t_head dk with HVar v => is_hidden (w_sort v) | _ => false end)) ks in
          if (v : bool) then ret (negb (is_hidden (o_res o))) else allM (isDirectObservation_ n) ks
      end
  end.
Definition isDirectObservation (t : TermId) : M bool := gassed (fun n => isDirectObservation_ n t).

(** The operations above hidden arguments; none when one is not in [l]. *)
Fixpoint dependents_ (n : nat) (l : list Op) (t : TermId) (acc : list Op) : M (option (list Op)) :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar _ => ret (Some acc)
      | HOp o =>
          let* ks := subsOf d in
          let* r := loopM (fun acc k =>
            let* a := dependents_ n l k acc in
            match a with
            | None => ret (Done None)
            | Some acc =>
                let* so := sortOf k in
                ret (if is_hidden so then Done (Some acc) else Next acc)
            end) acc ks in
          ret (match r with
               | Done None => None
               | Done (Some acc) => if has_opl l o then Some (addnew op_eqb o acc) else None
               | Next acc =>
                   if is_hidden (o_res o) then
                     if has_opl l o then Some (addnew op_eqb o acc) else None
                   else Some acc
               end)
      end
  end.
Definition dependents (t : TermId) (l : list Op) : M (option (list Op)) :=
  gassed (fun n => dependents_ n l t []).

Definition isFlat (t : TermId) : M bool :=
  let* ks := kids t in
  allM (fun k => let* d := getT k in ret (negb (is_hidden (t_sort d)) || t_isVar d)) ks.

Fixpoint preserves_ (n : nat) (key : Op) (cols cobasis : list Op) (t : TermId) : M bool :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar _ => ret true
      | HOp o =>
          let* ks := subsOf d in
          let* hidden := filterM (fun k => fmap is_hidden (sortOf k)) ks in
          if op_eqb o key then
            allM (fun k =>
              let* dk := getT k in
              match t_head dk with
              | HVar _ => ret true
              | HOp p => andM (isFlat k) (ret (has_opl cobasis p))
              end) hidden
          else if has_opl cols o then allM (preserves_ n key cols cobasis) hidden
          else ret false
      end
  end.
Definition preserves (key : Op) (cols cobasis : list Op) (t : TermId) : M bool :=
  gassed (fun n => preserves_ n key cols cobasis t).

(** [mth(x..)], with the shape of hidden elements put in. *)
Definition methodTerm (s : ModData) (o : Op) (shapes : list (Srt * Equation))
    : M (TermId * TermId * VarList) :=
  let* (orig, vl) := createTerm o [] in
  let* t := foldM (fun t '(k, so) =>
    match lookupP srt_eqb shapes so with
    | None => ret t
    | Some e =>
        let* ks := kids t in
        let* x := getT ks!!k in
        let* v := getT (e_right e) in
        match t_var x, t_var v with
        | Some x, Some v =>
            let* y := substVar (Some s) (e_left e) v ks!!k in substVar (Some s) t x y
        | _, _ => ret t
        end
    end) orig (zipi (o_args o)) in
  ret (orig, t, vl).

(** [o] applied to fresh variables, but to [t] at argument [k]. *)
Definition around (s : ModData) (o : Op) (vl : VarList) (k : nat) (t : TermId) : M TermId :=
  let* (a, _) := createTerm o vl in
  let* ks := kids a in
  let* d := getT ks!!k in
  match t_var d with Some x => substVar (Some s) a x t | None => ret a end.

(** What [getCobasis] collects. *)
Record Cob := mkCob {
  c_basis : list Op;
  c_cols : list Op;
  c_valid : list Op;
  c_depend : list (Op * list Op);
  c_terms : list (Op * list TermId)
}.
Definition with_basis (b : list Op) (c : Cob) : Cob :=
  mkCob b (c_cols c) (c_valid c) (c_depend c) (c_terms c).

(** The cobasis of a module.  With [valid], also find the operations below
    which coinduction hypotheses can be used. *)
Definition getCobasis (m : ModId) (valid : bool) : M (list Op * list Op) :=
  let* s := getMod m in
  let* atts := filterM is_attribute (m_ops s) in
  let* mths := filterM is_method (m_ops s) in
  let* shapes := hiddenShapes s in
  let* c := foldM (fun c mo =>
    let* (p, vl) := methodTerm s mo shapes in
    let '(orig, mt) := p in
    let* so := sortOf mt in
    foldM (fun c a =>
      let* sys := is_sys_op a in
      if o_const a || sys then ret c else
      foldM (fun c '(k, want) =>
        if negb (is_sub s so want) then ret c else
        let* (known, c) :=
          if negb valid && negb (orig =? mt) then
            let* t := around s a vl k orig in
            let* t := quietNf m t in
            let* (ok, b) := collectMethods t (c_basis c) in
            ret (ok, with_basis b c)
          else ret (false, c) in
        if (known : bool) then ret c else
        let* t := around s a vl k mt in
        let* t := quietNf m t in
        let* (ok, b) := collectMethods t (c_basis c) in
        if negb ok && negb (has_opl b mo) then ret (with_basis (b ++ [mo]) c)
        else
          let* d := isDirectObservation t in
          ret (mkCob b (if (d : bool) then c_cols c ++ [mo] else c_cols c)
                 (c_valid c) (c_depend c) (c_terms c))) c (zipi (o_args a))) c atts)
    (mkCob [] [] [] [] []) mths in
  let* c := repeatM (fun '(j, c) =>
    match nth_error (c_basis c) j with
    | None => ret (Done c)
    | Some co =>
        if o_const co then ret (Next (S j, c)) else
        let* c := foldM (fun c mo =>
          if has_opl (c_basis c) mo then ret c else
          let* (p, vl) := methodTerm s mo shapes in
          let mt := snd p in
          foldM (fun c '(k, want) =>
            let* so := sortOf mt in
            if negb (is_sub s so want) then ret c else
            let* t := around s co vl k mt in
            let* t := if valid then quietNf m t else normalForm m t in
            let* ok := judge t (c_basis c) in
            if negb ok then ret (with_basis (c_basis c ++ [mo]) c)
            else if negb valid || has_opl (c_valid c) mo then ret c
            else
              let* d := dependents t (c_cols c) in
              let v := c_valid c ++ [mo] in
              ret (match d with
                   | Some ops =>
                       mkCob (c_basis c) (c_cols c) v (putP op_eqb (c_depend c) mo ops) (c_terms c)
                   | None =>
                       let old := odflt [] (lookupP op_eqb (c_terms c) mo) in
                       mkCob (c_basis c) (c_cols c) v (c_depend c)
                         (putP op_eqb (c_terms c) mo (old ++ [t]))
                   end)) c (zipi (o_args co))) c mths in
        ret (Next (S j, c))
    end) (0, c) in
  let* basis := foldM (fun b a =>
    let* sys := is_sys_op a in
    ret (if negb sys && existsb is_hidden (o_args a) then a :: b else b)) (c_basis c) atts in
  if negb valid then ret (basis, []) else
  let fix settle (n : nat) (done : list Op) (dep : list (Op * list Op)) : list Op :=
    match n with
    | 0 => done
    | S n =>
        match find (fun p => forallb (has_opl done) (snd p)) dep with
        | None => done
        | Some (k, _) => settle n (done ++ [k]) (filter (fun p => negb (op_eqb (fst p) k)) dep)
        end
    end in
  let done := settle (S (length (c_depend c))) [] (c_depend c) in
  let* pres := filterM (fun '(k, ts) =>
    if has_opl done k then ret false else allM (preserves k done basis) ts) (c_terms c) in
  ret (basis, done ++ map fst pres).

Definition cobasisFor (m : ModId) (so : Srt) : M (list Op) :=
  let* s := getMod m in
  let* (b, _) := getCobasis m false in
  ret (filter (fun o => existsb (is_sub s so) (o_args o)) b).

(** A pair of terms to be proved equal. *)
Record Goal := mkGoal {
  gl_sort : Srt;
  gl_left : TermId;
  gl_right : TermId;
  gl_oldLeft : TermId;
  gl_oldRight : TermId;
  gl_vars : VarList
}.

Definition union (a b : list string) : list string := fold_left (fun l x => addnew String.eqb x l) b a.

(** Normal form with the equations of the module and, at the top and below
    the operations [valid], with the assumed equations. *)
Fixpoint coindNf_ (n : nat) (g : Engine) (m : ModId) (s : ModData) (assume : list Equation)
    (valid : list Op) (t : TermId) : M TermId :=
  match n with
  | 0 => out_of_gas
  | S n =>
      modT t (set_t_changed false) ;;
      let* dt := getT t in
      let used := odflt [] (t_usedeq dt) in
      let* result := normalForm m t in
      let* target := firstM (fun '(i, e) =>
        let* h := getMatch g result (e_left e) in
        match h with
        | None => ret None
        | Some h =>
            let* x := substT s h (e_right e) in
            let* d := getT x in
            let* x :=
              match t_head d with
              | HOp o =>
                  let* y := minimumTerm s o (t_subs d) in
                  match y with Some y => ret y | None => let* ks := subsOf d in mkT s o ks end
              | _ => ret x
              end in
            ret (Some (x, used ++ ["C" ^^ show_nat (S i)]))
        end) (zipi assume) in
      let finish (flag : bool) (used : list string) (r : TermId) : M TermId :=
        when flag (modT r (fun d => set_t_coindAssume true (set_t_usedeq (Some used) d))) ;; ret r in
      match target with
      | Some (x, used) =>
          modT x (set_t_usedeq (Some used)) ;;
          let* r := coindNf_ n g m s assume valid x in
          modT r (set_t_changed true) ;;
          finish true used r
      | None =>
          let* d := getT result in
          match t_head d with
          | HVar _ => ret result
          | HOp o =>
              if negb (has_opl valid o) then ret result else
              let* ks := subsOf d in
              let* (p, flags) := foldM (fun '((args, used), (flag, changed)) k =>
                let* a := coindNf_ n g m s assume valid k in
                let* ad := getT a in
                let hit := negb flag && t_coindAssume ad in
                ret ((args ++ [a], if hit then union used (odflt [] (t_usedeq ad)) else used),
                     (flag || hit, changed || t_changed ad))) (([], used), (false, false)) ks in
              let '(args, used) := p in
              let '(flag, changed) := flags in
              let* r := mkT s o args in
              let* r := if (changed : bool) then coindNf_ n g m s assume valid r else ret r in
              finish flag used r
          end
      end
  end.

Definition dashes : string := "-----------------------------------------".

(** Expand a goal by one operation of the cobasis: none when it fails. *)
Definition expandBy (g : Engine) (m : ModId) (p : Goal) (assume : list Equation) (o : Op)
    (valid : list Op) (trace : bool) : M (option (list Goal)) :=
  let* s := getMod m in
  let say x := when trace (putLn x) in
  let* r := loopM (fun pool i =>
    let* sl := sortOf (gl_left p) in
    let* sr := sortOf (gl_right p) in
    let want := (o_args o)!!i in
    if negb (is_sub s sl want && is_sub s sr want) then ret (Next pool) else
    when trace (
      let* a := strT (gl_oldLeft p) in
      let* b := strT (gl_oldRight p) in
      let* c := opStr s o in
      putLn (format (cat ["target is: "; a; " == "; b])) ;;
      putLn ("expand by: " ^^ c)) ;;
    let* (t, vars) := createTerm o (gl_vars p) in
    let* t :=
      if is_hidden (o_res o) then ret t else
      let* ks := kids t in
      let* h := foldM (fun h '(j, (so, k)) =>
        if j =? i then ret h else
        let* c := newOp (cat ["~sysconst~"; s_name so; "-"; show_nat j]) [] so None in
        let* d := getT k in
        match t_var d with
        | Some v => let* c := mk0 c [] in ret (subst_put h v c)
        | None => ret h
        end) [] (zipi (combine (o_args o) ks)) in
      substT s h t in
    let* ks := kids t in
    let* d := getT ks!!i in
    match t_var d with
    | None => ret (Next pool)
    | Some x =>
        let* oldLeft := substVar (Some s) t x (gl_oldLeft p) in
        let* oldRight := substVar (Some s) t x (gl_oldRight p) in
        let* l := copyT (Some s) oldLeft in
        let* l := normalForm m l in
        let* r := copyT (Some s) oldRight in
        let* r := normalForm m r in
        let sayNf l r := when trace (
          let* a := strT l in
          let* b := strT r in
          putLn ("     nf: " ^^ format_at 7 (if slen a <? slen b then a else b))) in
        let hidden := is_hidden (o_res o) in
        let* same := if hidden then eqIn s l r else ret false in
        if (same : bool) then
          say "reduced to: true" ;; sayNf l r ;; say dashes ;; ret (Next pool)
        else
        let nf t := gassed (fun n => coindNf_ n g m s assume valid t) in
        let* l := nf l in
        let* r := nf r in
        let* ld := getT l in
        let* rd := getT r in
        let used := union (odflt [] (t_usedeq ld)) (odflt [] (t_usedeq rd)) in
        let head := if t_coindAssume ld || t_coindAssume rd
                    then cat ["deduced using ("; join ", " used; ") : "] else "reduced to: " in
        cleanCache ;;
        let* same := eqIn s l r in
        when (trace && negb same) (
          let* a := strT l in let* b := strT r in putLn (format (cat [head; a; " == "; b]))) ;;
        if hidden && negb same then
          say dashes ;;
          ret (Next (pool ++ [mkGoal (gl_sort p) l r oldLeft oldRight vars]))
        else if negb (is_hidden (t_sort ld)) && negb same then say dashes ;; ret (Done tt)
        else say (head ^^ "true") ;; sayNf l r ;; say dashes ;; ret (Next pool)
    end) [] (seq 0 (arity o)) in
  ret (match r with Next pool => Some pool | Done _ => None end).

(** Prove [left == right] by coinduction; both are reduced first. *)
Definition behavioralReduce (m : ModId) (left right : TermId) (trace : bool) : M bool :=
  let* s := getMod m in
  (* the two sides are reduced on their own, not as parts of the equation *)
  modT left (set_t_parent None) ;;
  modT right (set_t_parent None) ;;
  let* oldLeft := copyT (Some s) left in
  let* l := normalForm m left in
  let* oldRight := copyT (Some s) right in
  let* r := normalForm m right in
  cleanCache ;;
  let* same := eqIn s l r in
  if (same : bool) then ret true else
  let* so := sortOf l in
  let* sr := sortOf r in
  if negb (srt_eqb so sr && is_hidden so) then ret false else
  let* (cobasis, valid) := getCobasis m true in
  let* g := newEngine m in
  let add_rule (i : nat) (e : Equation) : M unit := when trace (
    let* x := eqnStr e in
    putLn (format (cat ["add rule (C"; show_nat i; ") : "; sdrop 3 x])) ;;
    putLn dashes) in
  let* e := newEqn l r None "" in
  when trace (
    let* a := strT l in
    let* b := strT r in
    putLn (format (cat ["reduced to: "; a; " == "; b])) ;;
    putLn dashes) ;;
  add_rule 1 e ;;
  let* start := now in
  repeatM (fun '(goals, assume) =>
    match goals with
    | [] => ret (Done true)
    | goal :: goals =>
        let* new := loopM (fun new o =>
          let* l := expandBy g m goal assume o valid trace in
          ret (match l with Some l => Next (new ++ l) | None => Done tt end)) [] cobasis in
        match new with
        | Done _ => ret (Done false)
        | Next new =>
            let* assume := foldM (fun assume x =>
              let* e := newEqn (gl_left x) (gl_right x) None "" in
              let assume := assume ++ [e] in
              add_rule (length assume) e ;;
              ret assume) assume new in
            let* k := now in
            if (600000 <? k - start)%Z then fail EMod "timeout: BOBJ could not determine the result"
            else ret (Next (goals ++ new, assume))
        end
    end) ([mkGoal so l r oldLeft oldRight []], [e]).
