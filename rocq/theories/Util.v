(** Lists, strings, numbers, finite maps and growable arrays. *)

From Stdlib Require Import String List Ascii Bool Arith NArith ZArith Lia.
From Stdlib Require Import FMapAVL OrderedTypeEx DecimalString.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** Strings use [^^], lists [++]. *)
Notation "a ^^ b" := (String.append a b) (at level 59, right associativity).

(** * Default values, for reads outside of a list *)

Class Inh (A : Type) := inh : A.
#[global] Instance inh_nat : Inh nat := 0.
#[global] Instance inh_Z : Inh Z := 0%Z.
#[global] Instance inh_string : Inh string := "".
#[global] Instance inh_list {A} : Inh (list A) := [].
#[global] Instance inh_option {A} : Inh (option A) := None.
#[global] Instance inh_pair {A B} `{Inh A, Inh B} : Inh (A * B) := (inh, inh).

(** * Finite maps with strings as keys *)

Module SM := FMapAVL.Make String_as_OT.
Definition sm_get {A} (k : string) (m : SM.t A) : option A := SM.find k m.

(** * Options *)

Definition odflt {A} (d : A) (o : option A) : A := match o with Some x => x | None => d end.
Definition is_some {A} (o : option A) : bool := match o with Some _ => true | None => false end.
Definition is_none {A} (o : option A) : bool := negb (is_some o).
Definition or_else {A} (o o' : option A) : option A := match o with Some _ => o | None => o' end.
Definition obind {A B} (o : option A) (f : A -> option B) : option B :=
  match o with Some x => f x | None => None end.
Definition olist {A} (o : option A) : list A := match o with Some x => [x] | None => [] end.
Definition ojoin {A} (o : option (option A)) : option A := match o with Some x => x | None => None end.
Definition oeqb {A} (eqb : A -> A -> bool) (a b : option A) : bool :=
  match a, b with Some x, Some y => eqb x y | None, None => true | _, _ => false end.

(** * Lists *)

Definition is_nil {A} (l : list A) : bool := match l with [] => true | _ => false end.
Definition nthd {A} `{Inh A} (l : list A) (i : nat) : A := nth i l inh.
Notation "l !! i" := (nthd l i) (at level 9, i at level 9, format "l !! i").
Definition memb {A} (eqb : A -> A -> bool) (x : A) (l : list A) : bool := existsb (eqb x) l.
Definition smem : string -> list string -> bool := memb String.eqb.
Definition addnew {A} (eqb : A -> A -> bool) (x : A) (l : list A) : list A :=
  if memb eqb x l then l else l ++ [x].

Fixpoint list_eqb {A} (eqb : A -> A -> bool) (l l' : list A) : bool :=
  match l, l' with
  | [], [] => true
  | x :: l, y :: l' => eqb x y && list_eqb eqb l l'
  | _, _ => false
  end.

Fixpoint find_index {A} (p : A -> bool) (l : list A) : option nat :=
  match l with
  | [] => None
  | x :: l => if p x then Some 0 else option_map S (find_index p l)
  end.

Fixpoint filter_map {A B} (f : A -> option B) (l : list A) : list B :=
  match l with
  | [] => []
  | x :: l => match f x with Some y => y :: filter_map f l | None => filter_map f l end
  end.

Fixpoint set_nth {A} (n : nat) (x : A) (l : list A) : list A :=
  match l with
  | [] => []
  | y :: l => match n with 0 => x :: l | S n => y :: set_nth n x l end
  end.
Fixpoint modify_nth {A} (n : nat) (f : A -> A) (l : list A) : list A :=
  match l with
  | [] => []
  | y :: l => match n with 0 => f y :: l | S n => y :: modify_nth n f l end
  end.
Fixpoint erase_nth {A} (n : nat) (l : list A) : list A :=
  match l with
  | [] => []
  | y :: l => match n with 0 => l | S n => y :: erase_nth n l end
  end.
Definition insert_nth {A} (n : nat) (x : A) (l : list A) : list A := firstn n l ++ x :: skipn n l.
(** Elements from position [a] up to, not including, [b]. *)
Definition slice {A} (a b : nat) (l : list A) : list A := firstn (b - a) (skipn a l).
Definition lastd {A} `{Inh A} (l : list A) : A := last l inh.
Fixpoint last_opt {A} (l : list A) : option A :=
  match l with [] => None | [x] => Some x | _ :: l => last_opt l end.
Definition zipi {A} (l : list A) : list (nat * A) := combine (seq 0 (length l)) l.
(** The numbers from [a] up to, not including, [b]. *)
Definition range (a b : nat) : list nat := seq a (b - a).

Definition lookupP {A B} (eqb : A -> A -> bool) (l : list (A * B)) (a : A) : option B :=
  option_map snd (find (fun p => eqb (fst p) a) l).
Definition putP {A B} (eqb : A -> A -> bool) (l : list (A * B)) (a : A) (b : B) : list (A * B) :=
  match find_index (fun p => eqb (fst p) a) l with
  | Some i => modify_nth i (fun p => (fst p, b)) l
  | None => l ++ [(a, b)]
  end.

(** ** Stable insertion sort, for short lists *)

Section Sort.
  Context {A : Type} (lt : A -> A -> bool).
  Fixpoint insert_sorted (x : A) (l : list A) : list A :=
    match l with
    | [] => [x]
    | y :: l' => if lt x y then x :: l else y :: insert_sorted x l'
    end.
  Definition isort (l : list A) : list A := fold_left (fun acc x => insert_sorted x acc) l [].
End Sort.

Definition str_ltb (a b : string) : bool :=
  match String.compare a b with Lt => true | _ => false end.

(** * Growable arrays

    The mutable arrays of the Lean version are balanced trees here, indexed
    by the binary digits of the position.  [arr_get_push] and its companions
    at the end of this file say that they behave like arrays. *)

Inductive tree (A : Type) := Leaf | Node (l : tree A) (x : option A) (r : tree A).
Arguments Leaf {A}.
Arguments Node {A} l x r.

Section Tree.
  Context {A : Type}.

  Fixpoint tget (t : tree A) (i : nat) : option A :=
    match t with
    | Leaf => None
    | Node l x r =>
        if i =? 0 then x
        else if Nat.odd i then tget l (Nat.div2 i) else tget r (Nat.div2 i - 1)
    end.

  (** [n] bounds the depth. *)
  Fixpoint tput (n : nat) (t : tree A) (i : nat) (v : A) : tree A :=
    match n with
    | 0 => t
    | S n =>
        let '(l, x, r) := match t with Leaf => (Leaf, None, Leaf) | Node l x r => (l, x, r) end in
        if i =? 0 then Node l (Some v) r
        else if Nat.odd i then Node (tput n l (Nat.div2 i) v) x r
        else Node l x (tput n r (Nat.div2 i - 1) v)
    end.
End Tree.

Record arr (A : Type) := mkArr { arr_size : nat; arr_tree : tree A }.
Arguments mkArr {A}. Arguments arr_size {A}. Arguments arr_tree {A}.

Definition arr_empty {A} : arr A := mkArr 0 Leaf.
Definition arr_get {A} (a : arr A) (i : nat) : option A := tget (arr_tree a) i.
Definition arr_getd {A} `{Inh A} (a : arr A) (i : nat) : A := odflt inh (arr_get a i).
Definition arr_push {A} (a : arr A) (x : A) : arr A :=
  mkArr (S (arr_size a)) (tput (S (arr_size a)) (arr_tree a) (arr_size a) x).
Definition arr_set {A} (a : arr A) (i : nat) (x : A) : arr A :=
  if i <? arr_size a then mkArr (arr_size a) (tput (S i) (arr_tree a) i x) else a.
Definition arr_modify {A} (a : arr A) (i : nat) (f : A -> A) : arr A :=
  match arr_get a i with Some x => arr_set a i (f x) | None => a end.
(** The first [n] elements. *)
Definition arr_cut {A} (a : arr A) (n : nat) : arr A :=
  if n <? arr_size a then mkArr n (arr_tree a) else a.
Definition arr_list {A} (a : arr A) : list A := filter_map (arr_get a) (seq 0 (arr_size a)).
Definition arr_of_list {A} (l : list A) : arr A := fold_left arr_push l arr_empty.
(** [n] more elements [x]. *)
Fixpoint arr_fill {A} (n : nat) (x : A) (a : arr A) : arr A :=
  match n with 0 => a | S n => arr_fill n x (arr_push a x) end.

(** * Characters *)

Definition code (c : ascii) : nat := nat_of_ascii c.
Definition nl : string := String (ascii_of_nat 10) "".
Definition is_sp (c : ascii) : bool :=
  let n := code c in (n =? 32) || (n =? 10) || (n =? 9) || (n =? 13).
Definition is_digit (c : ascii) : bool := let n := code c in (48 <=? n) && (n <=? 57).
Definition is_alpha (c : ascii) : bool :=
  let n := code c in ((65 <=? n) && (n <=? 90)) || ((97 <=? n) && (n <=? 122)).
Definition ceqb : ascii -> ascii -> bool := Ascii.eqb.

(** * Strings

    Strings are sequences of bytes that hold UTF-8 text.  [slen] counts
    characters, positions count bytes. *)

Definition blen (s : string) : nat := String.length s.
Definition is_cont (c : ascii) : bool := let n := code c in (128 <=? n) && (n <? 192).
Definition chars : string -> list ascii := list_ascii_of_string.
Definition of_chars : list ascii -> string := string_of_list_ascii.

(** The byte where the character number [n] begins, if there is one. *)
Fixpoint char_pos_go (k n i : nat) (s : string) : option nat :=
  match k with
  | 0 => None
  | S k =>
      match String.get i s with
      | None => None
      | Some c =>
          if is_cont c then char_pos_go k n (S i) s
          else match n with 0 => Some i | S n => char_pos_go k n (S i) s end
      end
  end.
Definition char_pos (n : nat) (s : string) : option nat := char_pos_go (S (blen s)) n 0 s.
(** Count characters, and line ends, between two bytes. *)
Fixpoint count_from (p : ascii -> bool) (s : string) (k i n : nat) : nat :=
  match k with
  | 0 => n
  | S k => count_from p s k (S i) (match String.get i s with Some c => if p c then S n else n | None => n end)
  end.
Definition slen (s : string) : nat := count_from (fun c => negb (is_cont c)) s (blen s) 0 0.

Definition starts (p s : string) : bool := String.prefix p s.
Definition sdrop (n : nat) (s : string) : string := String.substring n (blen s - n) s.
Definition stake (n : nat) (s : string) : string := String.substring 0 n s.
Definition drop_right (n : nat) (s : string) : string := stake (blen s - n) s.
Definition ends (p s : string) : bool :=
  (blen p <=? blen s) && String.eqb (sdrop (blen s - blen p) s) p.
Definition sempty (s : string) : bool := blen s =? 0.
Definition cat (l : list string) : string := String.concat "" l.
Definition join (sep : string) (l : list string) : string := String.concat sep l.
Definition char_at (s : string) (i : nat) : option ascii := String.get i s.
(** These go through the text by position, without making a list of it. *)
Fixpoint sall_go (p : ascii -> bool) (s : string) (k i : nat) : bool :=
  match k with
  | 0 => true
  | S k => match String.get i s with Some c => if p c then sall_go p s k (S i) else false | None => true end
  end.
Definition sall (p : ascii -> bool) (s : string) : bool := sall_go p s (blen s) 0.
Definition sany (p : ascii -> bool) (s : string) : bool := negb (sall (fun c => negb (p c)) s).
Definition shas (s : string) (c : ascii) : bool := sany (ceqb c) s.

Definition is_sp_at (s : string) (i : nat) : bool :=
  match String.get i s with Some c => is_sp c | None => false end.
(** Where the white space at the end begins, and where the text begins. *)
Fixpoint end_go (k : nat) (s : string) : nat :=
  match k with 0 => 0 | S j => if is_sp_at s j then end_go j s else k end.
Fixpoint begin_go (k i : nat) (s : string) : nat :=
  match k with 0 => i | S k => if is_sp_at s i then begin_go k (S i) s else i end.
Definition trim_end (s : string) : string :=
  let e := end_go (blen s) s in if e =? blen s then s else stake e s.
Fixpoint drop_while {A} (p : A -> bool) (l : list A) : list A :=
  match l with [] => [] | c :: l' => if p c then drop_while p l' else l end.
(** Remove white space on both sides. *)
Definition trim (s : string) : string :=
  let s := trim_end s in
  let b := begin_go (blen s) 0 s in if b =? 0 then s else sdrop b s.

(** All parts between the characters that satisfy [d]; at least one.  A part
    began at [from]. *)
Fixpoint split_go (d : ascii -> bool) (s : string) (k from i : nat) (acc : list string) : list string :=
  match k with
  | 0 => rev (String.substring from (i - from) s :: acc)
  | S k =>
      if match String.get i s with Some c => d c | None => false end
      then split_go d s k (S i) (S i) (String.substring from (i - from) s :: acc)
      else split_go d s k from (S i) acc
  end.
Definition split_by (d : ascii -> bool) (s : string) : list string := split_go d s (blen s) 0 0 [].
(** The maximal runs of characters that do not satisfy [d]. *)
Definition tokenize_by (d : ascii -> bool) (s : string) : list string :=
  filter (fun w => negb (sempty w)) (split_by d s).
Definition tokenize : string -> list string := tokenize_by is_sp.
Definition split_char (c : ascii) : string -> list string := split_by (ceqb c).

(** Position of the first occurrence of [pat], from position [i]. *)
Fixpoint find_sub (n : nat) (pat s : string) (i : nat) : option nat :=
  match n with
  | 0 => None
  | S n =>
      if blen s <? i + blen pat then None
      else if String.eqb (String.substring i (blen pat) s) pat then Some i
      else find_sub n pat s (S i)
  end.
Definition sindex (pat s : string) : option nat := find_sub (S (blen s)) pat s 0.
Definition has_sub (s pat : string) : bool := is_some (sindex pat s).
(** Text before and after the first occurrence of [pat]. *)
Definition cut (s pat : string) : option (string * string) :=
  match sindex pat s with
  | Some i => Some (stake i s, sdrop (i + blen pat) s)
  | None => None
  end.

(** * Numbers *)

Definition digits_value (l : list ascii) : Z :=
  fold_left (fun n c => n * 10 + (Z.of_nat (code c) - 48))%Z l 0%Z.
Definition all_digits (s : string) : bool := sall is_digit s.
(** The value of a string of digits, 0 for the empty string. *)
Definition value_of (s : string) : Z := digits_value (chars s).

(** Java's [Integer.parseInt]: an optional sign, then digits, within 32 bits. *)
Definition parse_int (s : string) : option Z :=
  let '(neg, ds) :=
    if starts "-" s then (true, sdrop 1 s)
    else if starts "+" s then (false, sdrop 1 s) else (false, s) in
  if sempty ds || negb (all_digits ds) then None
  else
    let n := value_of ds in
    let v := if (neg : bool) then Z.opp n else n in
    if (v <? -2147483648)%Z || (2147483647 <? v)%Z then None else Some v.

(** Java's [int] arithmetic wraps around. *)
Definition wrap32 (n : Z) : Z := (Z.modulo (n + 2147483648) 4294967296 - 2147483648)%Z.

Definition show_N (n : N) : string := NilZero.string_of_uint (N.to_uint n).
Definition show_Z (z : Z) : string := NilZero.string_of_int (Z.to_int z).
Definition show_nat (n : nat) : string := show_Z (Z.of_nat n).

(** Break a text into lines of about 70 characters. *)
Definition format_at (pre : nat) (txt : string) : string :=
  let '(r, _) :=
    fold_left (fun '(r, size) t =>
      let n := slen t in
      if size + n <? 70 then (" " :: t :: r, size + n + 1)
      else (" " :: t :: (nl ^^ "    ") :: r, 5 + n))
      (tokenize_by (fun c => (code c =? 32) || (code c =? 10)) txt) ([], pre) in
  cat (rev r).
Definition format : string -> string := format_at 0.

(** * Laws of the arrays *)

Section ArrayLaws.
  Context {A : Type}.

  Lemma odd_half i : Nat.odd i = true -> i = S (2 * Nat.div2 i).
  Proof. intro H. pose proof (Nat.div2_odd i) as E. rewrite H in E. simpl Nat.b2n in E. lia. Qed.

  Lemma even_half i : i <> 0 -> Nat.odd i = false -> i = 2 * (Nat.div2 i - 1) + 2.
  Proof. intros N H. pose proof (Nat.div2_odd i) as E. rewrite H in E. simpl Nat.b2n in E. lia. Qed.

  Lemma tget_leaf i : tget (@Leaf A) i = None.
  Proof. reflexivity. Qed.

  Lemma tget_tput_same n : forall (t : tree A) i v, i < n -> tget (tput n t i v) i = Some v.
  Proof.
    induction n as [|n IH]; intros t i v H; [lia|].
    cbn [tput]. destruct t as [|l x r].
    all: destruct (i =? 0) eqn:E0; [cbn; rewrite E0; reflexivity|].
    all: apply Nat.eqb_neq in E0; destruct (Nat.odd i) eqn:O; cbn [tget];
      rewrite (proj2 (Nat.eqb_neq i 0) E0), O; apply IH.
    all: try (pose proof (odd_half i O); lia); pose proof (even_half i E0 O); lia.
  Qed.

  Lemma tget_tput_other n : forall (t : tree A) i j v, i <> j -> tget (tput n t i v) j = tget t j.
  Proof.
    induction n as [|n IH]; intros t i j v H; [reflexivity|].
    assert (G : forall l x r, tget (if i =? 0 then Node l (Some v) r
        else if Nat.odd i then Node (tput n l (Nat.div2 i) v) x r
        else Node l x (tput n r (Nat.div2 i - 1) v)) j = tget (Node l x r) j).
    { intros l x r.
      destruct (i =? 0) eqn:E0.
      - apply Nat.eqb_eq in E0. cbn. destruct (j =? 0) eqn:J0; [apply Nat.eqb_eq in J0; lia|reflexivity].
      - apply Nat.eqb_neq in E0.
        destruct (Nat.odd i) eqn:O; cbn; destruct (j =? 0) eqn:J0; try reflexivity;
          apply Nat.eqb_neq in J0; destruct (Nat.odd j) eqn:P; try reflexivity; apply IH.
        + pose proof (odd_half i O). pose proof (odd_half j P). lia.
        + pose proof (even_half i E0 O). pose proof (even_half j J0 P). lia. }
    cbn [tput]. destruct t as [|l x r]; rewrite G; [|reflexivity].
    cbn. destruct (j =? 0); [reflexivity|]. destruct (Nat.odd j); reflexivity.
  Qed.

  Theorem arr_get_push_new (a : arr A) x : arr_get (arr_push a x) (arr_size a) = Some x.
  Proof. unfold arr_get, arr_push. cbn [arr_tree]. apply tget_tput_same. lia. Qed.

  Theorem arr_get_push_old (a : arr A) x i :
    i <> arr_size a -> arr_get (arr_push a x) i = arr_get a i.
  Proof. intro H. unfold arr_get, arr_push. cbn [arr_tree]. apply tget_tput_other. lia. Qed.

  Theorem arr_get_set_same (a : arr A) i x :
    i < arr_size a -> arr_get (arr_set a i x) i = Some x.
  Proof.
    intro H. unfold arr_get, arr_set. rewrite (proj2 (Nat.ltb_lt _ _) H). cbn [arr_tree].
    apply tget_tput_same. lia.
  Qed.

  Theorem arr_get_set_other (a : arr A) i j x :
    i <> j -> arr_get (arr_set a i x) j = arr_get a j.
  Proof.
    intro H. unfold arr_get, arr_set. destruct (i <? arr_size a); [|reflexivity].
    cbn [arr_tree]. apply tget_tput_other. exact H.
  Qed.

  Theorem arr_size_set (a : arr A) i x : arr_size (arr_set a i x) = arr_size a.
  Proof. unfold arr_set. destruct (i <? arr_size a); reflexivity. Qed.
End ArrayLaws.
