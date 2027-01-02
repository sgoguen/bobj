(** Applying single equations by hand, at a selected place. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util Names State Signature Term Simplify Engine.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Inductive SelKind := Range (b e : nat) | Seq (l : list nat) | Top | Within | SubSel (l : list nat).

(** A selected occurrence; the head of the list is taken first. *)
Definition Selection := list SelKind.

Definition sel_kind_str (k : SelKind) : string :=
  match k with
  | Range b e => if b <? e then cat ["["; show_nat b; ".."; show_nat e; "]"]
                 else cat ["["; show_nat b; "]"]
  | Seq l => parens (join " " (map show_nat l))
  | SubSel l => cat ["{"; join "," (map (fun i => show_nat (S i)) l); "}"]
  | Top => "top"
  | Within => "within term"
  end.
Definition sel_str (s : Selection) : string := join " of " (map sel_kind_str (rev s)).

Record Selected := mkSel { se_top : TermId; se_sel : TermId; se_pos : option nat }.

Definition cantApply : string := "the equation can't be applied".

Section Apply.
  Variable g : Engine.
  Let s := g_s g.

  Definition select_one (t : TermId) (k : SelKind) : M (option Selected) :=
    let* d := getT t in
    let op_name :=
      match t_head d with
      | HOp o => "found " ^^ clean_name o
      | HVar v => cat ["found a variable var "; w_name v; " : "; s_name (w_sort v)]
      end in
    let expect {A} (what : string) : M A :=
      fail ETerm (cat ["expect an associative "; what; "operator, but "; op_name]) in
    match k with
    | Top => ret (Some (mkSel t t None))
    | Within => ret None
    | Range b e =>
        match t_head d with
        | HVar _ => expect ""
        | HOp o =>
            let* a := getAttr o in
            if negb (a_assoc a) then expect "" else
            let* l := assocSubsG s t o in
            if (b <? 1) || (length l <? e) || (e <? b) then fail ETerm "incorrect selection range" else
            let before := firstn (b - 1) l in
            let after := skipn e l in
            let* mid := foldOp s o (slice (b - 1) e l) None in
            if is_nil before && is_nil after then
              modT mid (set_t_parent (t_parent d)) ;;
              ret (Some (mkSel mid mid None))
            else
              let* top := if is_nil before then ret mid
                          else let* x := foldOp s o before None in mkT s o [x; mid] in
              let* top := foldOp s o after (Some top) in
              ret (Some (mkSel top mid (Some (if is_nil before then 0 else 1))))
        end
    | Seq l =>
        let* x := foldM (fun x i =>
          let* ks := kids x in
          if (i <? 1) || (length ks <? i) then fail ETerm "can't select specified term"
          else ret ks!!(i - 1)) t l in
        let* dx := getT x in
        ret (Some (mkSel t x
          (if is_some (t_parent dx) then option_map (fun i => i - 1) (last_opt l) else None)))
    | SubSel l0 =>
        match t_head d with
        | HVar _ => expect "and commutative "
        | HOp o =>
            let* a := getAttr o in
            if negb (a_assoc a && a_comm a) then expect "and commutative " else
            let* l := assocSubsG s t o in
            if existsb (fun i => length l <=? i) l0 then fail ETerm "incorrect selection range" else
            let* mid := foldOp s o (map (nthd l) l0) None in
            let rest := map snd (filter (fun p => negb (memb Nat.eqb (fst p) l0)) (zipi l)) in
            let* top := foldOp s o rest (Some mid) in
            when (is_nil rest) (modT mid (set_t_parent (t_parent d))) ;;
            ret (Some (mkSel top mid (if is_nil rest then None else Some 0)))
        end
    end.

  Fixpoint select (t : TermId) (sel : Selection) : M (option Selected) :=
    match sel with
    | [] => select_one t Top
    | k :: next =>
        let* r := select_one t k in
        match r with
        | None => ret None
        | Some r =>
            if is_nil next then ret (Some r) else
            let* n := select (se_sel r) next in
            match n, se_pos r with
            | None, _ => ret None
            | Some n, Some p =>
                let* d := getT (se_sel r) in
                match t_parent d with
                | Some q => setKid q p (se_top n) ;; modT (se_top n) (set_t_parent (Some q))
                | None => ret tt
                end ;;
                ret (Some (mkSel (se_top r) (se_sel n) (or_else (se_pos n) (Some p))))
            | _, None => ret n
            end
        end
    end.

  (** Replace the selected part, recording a retract when the sort gets
      larger. *)
  Definition replaceAt (r : Selected) (new : TermId) : M TermId :=
    let* d := getT (se_sel r) in
    match se_pos r, t_parent d with
    | Some pos, Some p =>
        setKid p pos new ;;
        modT new (set_t_parent (Some p)) ;;
        let* pd := getT p in
        match t_head pd with
        | HVar _ => ret tt
        | HOp o =>
            let want := (o_args o)!!pos in
            let* so := sortOf new in
            when (negb (is_sub s so want) && is_sub s want so)
              (modT p (upd_t_retract (set_nth pos (Some want))))
        end ;;
        ret (se_top r)
    | _, _ => ret new
    end.

  (** The right side after a match, and the condition if it is still open. *)
  Definition instantiateRule (h : Subst) (rhs : TermId) (cond : option TermId)
      : M (TermId * option TermId) :=
    let* shift :=
      match cond with
      | None => ret None
      | Some c =>
          let* c := substT s h c in
          let* b := holdsValue c in
          ret (if (b : bool) then None else Some c)
      end in
    let* r := substT s h rhs in
    let* rd := getT r in
    let* r := match t_head rd with HOp o => minimumOr s o (t_subs rd) | _ => ret r end in
    ret (r, shift).

  (** Match at the top of a term, using part of an A or AC term if necessary. *)
  Definition rewriteTop (t left rhs : TermId) (cond : option TermId)
      : M (option (TermId * option TermId)) :=
    let* h := getMatch g t left in
    match h with
    | Some h => fmap Some (instantiateRule h rhs cond)
    | None =>
        let* d := getT t in
        match t_head d with
        | HVar _ => ret None
        | HOp o =>
            let* a := getAttr o in
            if a_assoc a && a_comm a then
              let* m := gassed (fun n => partAC g (recOf n g) t left) in
              match m with
              | None => ret None
              | Some m =>
                  let* (r, c) := instantiateRule (pm_subst m) rhs cond in
                  let* r := foldOp s o (pm_rest m) (Some r) in
                  ret (Some (r, c))
              end
            else if a_assoc a then
              let* m := gassed (fun n => partA g (recOf n g) t left) in
              match m with
              | None => ret None
              | Some m =>
                  let* (r, c) := instantiateRule (pm_subst m) rhs cond in
                  let* r := match pm_before m with Some b => mkT s o [b; r] | None => ret r end in
                  let* r := match pm_after m with Some b => mkT s o [r; b] | None => ret r end in
                  ret (Some (r, c))
              end
            else ret None
        end
    end.

  Definition checkCongruent (t : TermId) (pre : string) : M unit :=
    let* d := getT t in
    when (is_hidden (t_sort d)) (repeatM (fun cur =>
      match cur with
      | None => ret (Done tt)
      | Some p =>
          let* pd := getT p in
          if negb (is_hidden (t_sort pd)) then ret (Done tt) else
          match t_head pd with
          | HOp o =>
              let* a := getAttr o in
              when (negb (a_behavioral a))
                (fail ETerm (cat [pre; " since "; clean_name o; " is not congruent"]))
          | _ => ret tt
          end ;;
          ret (Next (t_parent pd))
      end) (t_parent d)).

  (** Apply once, at the first possible place. *)
  Fixpoint reduceBy_ (n : nat) (left rhs : TermId) (cond : option TermId) (t : TermId) : M TermId :=
    match n with
    | 0 => out_of_gas
    | S n =>
        checkCongruent t "the term can't be reduce" ;;
        let* r := rewriteTop t left rhs cond in
        match r with
        | Some (r, c) => when (is_some c) (modT r (set_t_cond c)) ;; ret r
        | None =>
            let* d := getT t in
            let* ks := subsOf d in
            let* r :=
              match t_head d with
              | HVar _ => ret None
              | HOp o =>
                  firstM (fun '(i, k) =>
                    let* r := tryOpt (reduceBy_ n left rhs cond k) in
                    match r with
                    | None => ret None
                    | Some r =>
                        let* rd := getT r in
                        modT r (set_t_cond None) ;;
                        let* t := mkT s o (set_nth i r ks) in
                        when (is_some (t_cond rd)) (modT t (set_t_cond (t_cond rd))) ;;
                        ret (Some t)
                    end) (zipi ks)
              end in
            match r with Some r => ret r | None => fail ETerm cantApply end
        end
    end.

  (** Java's [subst(term, map)]: an empty substitution keeps the term itself. *)
  Definition inst (h : Subst) (t : TermId) : M TermId := if is_nil h then ret t else substT s h t.

  Definition only_within (sel : Selection) : bool := match sel with [Within] => true | _ => false end.

  Definition applyRule (t : TermId) (e : Equation) (rv : bool) (sel : Selection) (h : Subst) : M TermId :=
    let* r := select t sel in
    let* l := inst h (if rv then e_right e else e_left e) in
    let* rt := inst h (if rv then e_left e else e_right e) in
    let* c := omapM (fun c => let* c := copyT (Some s) c in inst h c) (e_cond e) in
    match r with
    | Some r =>
        checkCongruent (se_sel r) "the equation can't be applied at the specified position" ;;
        let* x := rewriteTop (se_sel r) l rt c in
        match x with
        | Some (x, c) =>
            let* out := replaceAt r x in
            when (is_some c) (modT out (set_t_cond c)) ;;
            ret out
        | None =>
            let* d := getT (se_sel r) in
            match t_head d with
            | HVar _ => fail ETerm cantApply
            | HOp o =>
                let* a := getAttr o in
                fail ETerm (if a_assoc a then "the equation can't be applied at the specified position"
                            else cantApply)
            end
        end
    | None =>
        if only_within sel then gassed (fun n => reduceBy_ n l rt c t) else fail ETerm cantApply
    end.

  Definition reduceAt (t : TermId) (sel : Selection) : M TermId :=
    if only_within sel then reduce g t else
    let* r := select t sel in
    match r with
    | None => fail ETerm "can't apply reduction."
    | Some r => let* x := reduce g (se_sel r) in replaceAt r x
    end.
End Apply.
