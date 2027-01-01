(** Built-in arithmetic, and the clean-up of terms after rewriting. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith SpecFloat.
From Bobj Require Import Util Names Float State Signature Term.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition need {A} (t : option A) : M A :=
  match t with Some t => ret t | None => fail ETerm "null" end.

Definition constOf (s : ModData) (name : string) (so : Srt) : M TermId :=
  let* o := newOp name [] so (Some (s_mod so)) in mkT s o [].

Definition intConst (s : ModData) (v : Z) : M TermId :=
  let v := wrap32 v in
  constOf s (show_Z v)
    (if (0 <? v)%Z then sys_sort "NzNat" "NZNAT"
     else if (v =? 0)%Z then sys_sort "Zero" "NAT" else sys_sort "Int" "INT").
Definition floatSort : Srt := sys_sort "Float" "FLOAT".
Definition floatConst (s : ModData) (f : spec_float) : M TermId := constOf s (java_double f) floatSort.
Definition boolConst (s : ModData) (b : bool) : M TermId :=
  let* o := if b then trueOp else falseOp in mkT s o [].

Definition foldOp (s : ModData) (o : Op) (l : list TermId) (first : option TermId) : M TermId :=
  let* r := foldM (fun r t =>
    match r with
    | None => ret (Some t)
    | Some a => fmap Some (mkT s o [a; t])
    end) first l in
  need r.

(** The value [v] combined with the terms that are not numbers. *)
Definition withInt (s : ModData) (o : Op) (l : list TermId) (v : Z) : M TermId :=
  if (wrap32 v =? 0)%Z && negb (is_nil l) then foldOp s o l None
  else let* c := intConst s v in foldOp s o l (Some c).

Definition constName (t : TermId) : M (option string) :=
  let* d := getT t in
  ret (match t_head d with HOp o => if o_const o then Some (o_name o) else None | _ => None end).
Definition constInt (t : TermId) : M (option Z) := fmap (fun n => obind n parse_int) (constName t).
Definition num (t : TermId) : M Z :=
  let* v := constInt t in
  match v with Some v => ret v | None => fail ETerm "not a number" end.

Section Simplify.
  Variable s : ModData.
  Variable go : TermId -> M TermId.

  (** Split the arguments into numbers and other terms. *)
  Definition numbers (t : TermId) (o : Op) (ok : Z -> bool) : M (list Z * list TermId) :=
    let* xs := assocSubsG s t o in
    let* p := foldM (fun '(ns, rest) x =>
      let* x := go x in
      let* v := constInt x in
      ret (match v with
           | Some v => if ok v then (v :: ns, rest) else (ns, x :: rest)
           | None => (ns, x :: rest)
           end)) ([], []) xs in
    ret (rev (fst p), rev (snd p)).

  Definition simp_int (t : TermId) (o : Op) (ts : list TermId) (i : nat) : M (option TermId) :=
    let isC k := fmap t_isConst (getT ts!!k) in
    let un (f : Z -> option Z) : M (option TermId) :=
      let* c := isC 0 in
      if (c : bool) then let* v := num ts!!0 in omapM (intConst s) (f v) else ret None in
    let both {A} (f : Z -> Z -> option A) (k : A -> M TermId) : M (option TermId) :=
      let* c := andM (isC 0) (isC 1) in
      if (c : bool) then
        let* a := num ts!!0 in let* b := num ts!!1 in omapM k (f a b)
      else ret None in
    let cmp (f : Z -> Z -> bool) := both (fun a b => Some (f a b)) (boolConst s) in
    let bin (f : Z -> Z -> option Z) := both f (intConst s) in
    let divides := both (fun a b => if (a =? 0)%Z then None else Some (Z.rem b a =? 0)%Z) (boolConst s) in
    let sum ok :=
      let* (ns, rest) := numbers t o ok in
      fmap Some (withInt s o rest (fold_left (fun a b => wrap32 (a + b)) ns 0%Z)) in
    let prod ok :=
      let* (ns, rest) := numbers t o ok in
      let v := fold_left (fun a b => wrap32 (a * b)) ns 1%Z in
      fmap Some
        (if (v =? 1)%Z && negb (is_nil rest) then foldOp s o rest None
         else if (v =? 0)%Z then intConst s 0
         else withInt s o rest v) in
    let gt a b := (b <? a)%Z in
    let ge a b := (b <=? a)%Z in
    match i with
    | 10 => sum (fun v => 0 <? v)%Z
    | 11 => un (fun v => if 0 <? v then Some (v + 1) else None)%Z
    | 13 => un (fun v => if 0 <=? v then Some (v + 1) else None)%Z
    | 14 => un (fun v => if 0 <? v then Some (v - 1) else None)%Z
    | 15 => cmp gt
    | 16 => cmp Z.ltb
    | 17 => cmp Z.leb
    | 18 => cmp ge
    | 19 => sum (fun _ => true)
    | 20 => prod (fun v => 0 <=? v)%Z
    | 21 => divides
    | 22 => cmp Z.eqb
    | 23 => un (fun v => Some (- v))%Z
    | 24 => un (fun v => Some (v + 1))%Z
    | 25 => un (fun v => Some (v - 1))%Z
    | 26 => un (fun v => if v =? 0 then None else Some (- v))%Z
    | 27 => sum (fun _ => true)
    | 28 => bin (fun a b => Some (a - b))%Z
    | 29 => prod (fun _ => true)
    | 30 => cmp Z.ltb
    | 31 => cmp Z.leb
    | 32 => cmp gt
    | 33 => cmp ge
    | 34 => bin (fun a b => if b =? 0 then None else Some (Z.quot a b))%Z
    | 35 => bin (fun a b => if b =? 0 then None else Some (Z.rem a b))%Z
    | 36 => divides
    | _ => ret None
    end.

  Definition simp_float (t : TermId) (o : Op) (ts : list TermId) (i : nat) : M TermId :=
    let val x : M (option spec_float) :=
      let* n := constName x in
      ret (match n with
           | Some n => if sany is_digit n || String.eqb n "NaN" || ends "Infinity" n
                       then Some (parse_float n) else None
           | None => None
           end) in
    let args : M (list (TermId * option spec_float)) :=
      let* xs := assocSubsG s t o in
      mapM (fun x => let* x := go x in let* v := val x in ret (x, v)) xs in
    let rest (l : list (TermId * option spec_float)) :=
      map fst (filter (fun p => is_none (snd p)) l) in
    let vals (l : list (TermId * option spec_float)) := filter_map snd l in
    let fin (l : list TermId) (unit v : spec_float) : M TermId :=
      if feqb v unit then (if is_nil l then floatConst s f0 else foldOp s o l None)
      else let* c := floatConst s v in foldOp s o l (Some c) in
    let un (f : spec_float -> spec_float) : M TermId :=
      let* v := val ts!!0 in match v with Some v => floatConst s (f v) | None => ret t end in
    let ext (f : FloatExt -> spec_float -> spec_float) : M TermId :=
      let* h := gets s_host in un (f (h_floats h)) in
    let cmp (f : spec_float -> spec_float -> bool) : M TermId :=
      let* a := val ts!!0 in
      let* b := val ts!!1 in
      match a, b with Some a, Some b => boolConst s (f a b) | _, _ => ret t end in
    let* r := tryOpt
      match i with
      | 10 => let* l := args in fin (rest l) f0 (fold_left fadd (vals l) f0)
      | 11 =>
          let* l := args in
          fin (rest l) f0
            (match l with
             | [] => f0
             | (_, a) :: r => fold_left (fun x '(_, y) => fsub x (odflt f0 y)) r (odflt f0 a)
             end)
      | 12 =>
          let* l := args in
          let v := fold_left fmul (vals l) f1 in
          if feqb v f0 then floatConst s f0 else fin (rest l) f1 v
      | 13 =>
          let* a := val ts!!0 in
          let* b := val ts!!1 in
          match a, b with
          | Some a, Some b => if feqb b f0 then ret t else floatConst s (fdiv a b)
          | _, Some b => ret (if feqb b f1 then ts!!0 else t)
          | _, _ => ret t
          end
      | 14 => cmp fltb
      | 15 => cmp fleb
      | 16 => cmp (fun a b => fltb b a)
      | 17 => cmp (fun a b => fleb b a)
      | 18 => ext fx_exp
      | 19 => ext fx_log
      | 20 => un fsqrt
      | 21 => un fabs
      | 22 => ext fx_sin
      | 23 => ext fx_cos
      | 24 => ext fx_atan
      | 25 => floatConst s (parse_float "3.141592653589793")
      | 26 => un fneg
      | _ => ret t
      end in
    ret (odflt t r).

  Definition simp_other (t : TermId) (d : TermData) (o : Op) (ts : list TermId) : M (option TermId) :=
    let* lt := if String.eqb (o_name o) "_ < _" && is_atom_of (o_mod o) "QIDL"
               then is_sys_op o else ret false in
    let* early :=
      if (lt : bool) then
        let* a := constName ts!!0 in
        let* b := constName ts!!1 in
        match a, b with
        | Some a, Some b => fmap Some (boolConst s (str_ltb a b))
        | _, _ => ret None
        end
      else
        let* isR := is_retract o in
        if (isR : bool) then
          let* ks := subsOf d in
          let k := ks!!0 in
          let* so := sortOf k in
          if is_sub s so (o_res o) then ret (Some k)
          else if is_sub s so (o_args o)!!0 then
            match t_parent d with
            | None => ret None
            | Some p =>
                let* pd := getT p in
                let* ps := subsOf pd in
                ret (match find_index (Nat.eqb t) ps, t_head pd with
                     | Some i, HOp po => if srt_eqb (o_args po)!!i (o_res o) then Some k else None
                     | _, _ => None
                     end)
            end
          else ret None
        else ret None in
    match early with
    | Some _ => ret early
    | None =>
        let* r := mkT s o ts in
        let* rs := sortOf r in
        when (is_sub s (t_sort d) rs || negb (is_sub s rs (t_sort d))) (modT r (set_t_sort (t_sort d))) ;;
        ret (Some r)
    end.

  Definition simp_node (t : TermId) : M TermId :=
    let* d := getT t in
    match t_head d with
    | HVar _ => ret t
    | HOp o =>
        let* ks := subsOf d in
        let* ts := mapM go ks in
        let* bi := getBI in
        let generic (x : M (option TermId)) : M TermId :=
          let* r := tryOpt x in
          match r with
          | Some (Some r) => ret r
          | _ => let* r := tryOpt (mkT s o ts) in ret (odflt t r)
          end in
        match sm_get (o_key o) (b_intOps bi) with
        | Some i => generic (simp_int t o ts i)
        | None =>
            match sm_get (o_key o) (b_floatOps bi) with
            | Some i => simp_float t o ts i
            | None => generic (simp_other t d o ts)
            end
        end
    end.
End Simplify.

Fixpoint simplify_ (n : nat) (s : ModData) (t : TermId) : M TermId :=
  match n with 0 => out_of_gas | S n => simp_node s (simplify_ n s) t end.
Definition simplify (s : ModData) (t : TermId) : M TermId :=
  let* d := getT t in
  if t_hasRetract d || sys_sort_named s "Nat" "NAT" || sys_sort_named s "Int" "INT"
     || sys_sort_named s "Float" "FLOAT"
     || existsb (fun o => String.eqb (o_name o) "_ < _" && is_atom_of (o_mod o) "QIDL") (m_ops s)
  then gassed (fun n => simplify_ n s t)
  else ret t.
