(** Some properties of the interpreter that are proved.

    - Adding a pair of two different sorts to a table of subsorts that is a
      strict partial order gives a strict partial order: [sub_add_trans] and
      [sub_add_irrefl].  [sub_add_spec] says exactly which pairs it brings,
      and [sub_add_cycle] that a pair closing a cycle is refused.
    - Reading the name of a module inside of a term leaves the commands that
      are being read and the session as they were: [isolated_restores].

    The laws of the arrays that hold the state are in [Util.v].  Nothing is
    proved about matching and rewriting. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util Names State.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** * Lists as sets of sorts *)

Lemma srt_eqb_iff a b : srt_eqb a b = true <-> s_key a = s_key b.
Proof. unfold srt_eqb. apply String.eqb_eq. Qed.
Lemma srt_neqb_iff a b : srt_eqb a b = false <-> s_key a <> s_key b.
Proof. unfold srt_eqb. apply String.eqb_neq. Qed.

(** [x] is in [l]; sorts with the same key are the same sort. *)
Definition isin (x : Srt) (l : list Srt) : Prop := memb srt_eqb x l = true.

Lemma isin_iff x l : isin x l <-> exists y, In y l /\ s_key x = s_key y.
Proof.
  unfold isin, memb. rewrite existsb_exists.
  split; intros [y [H E]]; exists y; (split; [exact H|]); apply srt_eqb_iff; exact E.
Qed.

Lemma isin_key x x' l : s_key x = s_key x' -> isin x l <-> isin x' l.
Proof. intro E. rewrite !isin_iff, E. reflexivity. Qed.

Lemma isin_ins x v s : isin x (s_ins v s) <-> isin x v \/ s_key x = s_key s.
Proof.
  unfold s_ins, addnew. destruct (memb srt_eqb s v) eqn:M.
  - split; [tauto|]. intros [H|E]; [exact H|]. apply (isin_key x s v E). exact M.
  - rewrite !isin_iff. split.
    + intros [y [H E]]. apply in_app_iff in H as [H|[H|[]]]; subst; eauto.
    + intros [[y [H E]]|E]; [exists y|exists s]; rewrite in_app_iff; cbn; auto.
Qed.

Lemma isin_ins_all x l : forall v, isin x (fold_left s_ins l v) <-> isin x v \/ isin x l.
Proof.
  induction l as [|s l IH]; intro v; cbn [fold_left].
  - unfold isin at 3. cbn. intuition discriminate.
  - rewrite IH, isin_ins, !isin_iff. cbn [In]. split.
    + intros [[H|E]|[y [H E]]]; eauto 6.
    + intros [H|[y [[H|H] E]]]; subst; eauto 6.
Qed.

(** * The table *)

Lemma lookup_put (r : SubS) p v q :
  sub_kids (sub_put r p v) q = if srt_eqb p q then Some v else sub_kids r q.
Proof.
  unfold sub_kids, sub_put, lookupP, putP.
  induction r as [|[k w] r IH]; cbn.
  - destruct (srt_eqb p q); reflexivity.
  - destruct (srt_eqb k p) eqn:KP; cbn.
    + apply srt_eqb_iff in KP. unfold srt_eqb in *. rewrite KP.
      destruct (String.eqb (s_key p) (s_key q)); reflexivity.
    + destruct (find_index (fun p0 => srt_eqb (fst p0) p) r) as [i|] eqn:F; cbn in *;
        destruct (srt_eqb k q) eqn:KQ; cbn; try exact IH;
        destruct (srt_eqb p q) eqn:PQ; try reflexivity;
        apply srt_eqb_iff in KQ, PQ; apply srt_neqb_iff in KP; congruence.
Qed.

Lemma lookup_map (r : SubS) (f : list Srt -> list Srt) q :
  sub_kids (map (fun '(k, v) => (k, f v)) r) q = option_map f (sub_kids r q).
Proof.
  unfold sub_kids, lookupP. induction r as [|[k v] r IH]; cbn; [reflexivity|].
  destruct (srt_eqb k q); [reflexivity|exact IH].
Qed.

(** [c] is below [p] in the table. *)
Definition below (r : SubS) (p c : Srt) : Prop := isin c (odflt [] (sub_kids r p)).

Lemma below_key r p p' c c' :
  s_key p = s_key p' -> s_key c = s_key c' -> below r p c <-> below r p' c'.
Proof.
  intros P C. unfold below.
  replace (sub_kids r p') with (sub_kids r p).
  - apply isin_key. exact C.
  - unfold sub_kids, lookupP, srt_eqb. rewrite P. reflexivity.
Qed.

Definition same (a b : Srt) : Prop := s_key a = s_key b.
Lemma same_dec a b : same a b \/ ~ same a b.
Proof. unfold same. destruct (string_dec (s_key a) (s_key b)); auto. Qed.

(** ** Adding a pair *)

(** What is below what after [sub_add]: the old pairs, and everything at or
    below the new child under everything at or above the new parent. *)
Theorem sub_add_spec r p c r' :
  ~ same p c -> sub_add r p c = Some r' ->
  forall k x, below r' k x <->
    below r k x \/ ((same k p \/ below r k p) /\ (same x c \/ below r c x)).
Proof.
  intros N H k x. unfold sub_add in H.
  rewrite (proj2 (srt_neqb_iff p c) N) in H.
  set (pv := odflt [] (sub_kids r p)) in *. set (cv := odflt [] (sub_kids r c)) in *.
  destruct (memb srt_eqb p cv) eqn:M; [discriminate|]. injection H as <-.
  assert (NB : ~ below r c p) by (unfold below; fold cv; unfold isin; rewrite M; discriminate).
  set (f := fun v => if memb srt_eqb p v then fold_left s_ins cv (s_ins v c) else v).
  assert (F : forall v, isin x (f v) <-> isin x v \/ (isin p v /\ (same x c \/ isin x cv))).
  { intro v. unfold f, isin at 3. destruct (memb srt_eqb p v) eqn:E.
    - rewrite isin_ins_all, isin_ins. unfold same. assert (true = true) by reflexivity. tauto.
    - intuition discriminate. }
  replace (map _ _) with (map (fun '(k, v) => (k, f v)) (sub_put (sub_put r p (fold_left s_ins cv (s_ins pv c))) c cv)).
  2:{ apply map_ext. intros [a v]. unfold f. destruct (memb srt_eqb p v); reflexivity. }
  unfold below at 1. rewrite lookup_map, !lookup_put.
  change (isin x cv) with (below r c x) in F.
  destruct (srt_eqb c k) eqn:CK.
  { apply srt_eqb_iff in CK. cbn [option_map odflt]. rewrite F.
    rewrite (below_key r k c x x (eq_sym CK) eq_refl), (below_key r k c p p (eq_sym CK) eq_refl).
    change (isin x cv) with (below r c x). change (isin p cv) with (below r c p).
    unfold same. split; [tauto|]. intros [B|[[E|B] _]]; [tauto| |tauto]. destruct N. unfold same. congruence. }
  destruct (srt_eqb p k) eqn:PK.
  { apply srt_eqb_iff in PK. cbn [option_map odflt]. rewrite F, isin_ins_all, isin_ins.
    rewrite (below_key r k p x x (eq_sym PK) eq_refl).
    change (isin x pv) with (below r p x). change (isin x cv) with (below r c x).
    pose proof (eq_sym PK).
    unfold same. split; [tauto|]. intros [B|[_ B]]; tauto. }
  assert (~ same k p) by (apply srt_neqb_iff in PK; unfold same; congruence).
  unfold below at 1 2. destruct (sub_kids r k) as [v|]; cbn [option_map odflt].
  - rewrite F. tauto.
  - unfold isin at 1 2 3. cbn. intuition discriminate.
Qed.

(** A pair that would close a cycle is refused. *)
Theorem sub_add_cycle r p c : ~ same p c -> below r c p -> sub_add r p c = None.
Proof.
  intros N B. unfold sub_add. rewrite (proj2 (srt_neqb_iff p c) N).
  unfold below, isin in B. rewrite B. reflexivity.
Qed.

Definition transitive (r : SubS) := forall a b c, below r a b -> below r b c -> below r a c.
Definition irreflexive (r : SubS) := forall a, ~ below r a a.

Theorem sub_add_trans r p c r' :
  ~ same p c -> sub_add r p c = Some r' -> transitive r -> transitive r'.
Proof.
  intros N H T x y z. pose proof (sub_add_spec r p c r' N H) as S. rewrite !S.
  assert (K : forall a b, same a b -> forall q, (below r a q <-> below r b q) /\ (below r q a <-> below r q b)).
  { intros a b E q. split; apply below_key; auto. }
  intros [A|[A1 A2]] [B|[B1 B2]].
  - left. eauto.
  - right. split; [|exact B2]. right. destruct B1 as [E|B1]; [apply (K y p E x); exact A|eauto].
  - right. split; [exact A1|]. right. destruct A2 as [E|A2]; [apply (K y c E z); exact B|eauto].
  - right. split; [exact A1|exact B2].
Qed.

Theorem sub_add_irrefl r p c r' :
  ~ same p c -> sub_add r p c = Some r' -> transitive r -> irreflexive r -> irreflexive r'.
Proof.
  intros N H T I x. rewrite (sub_add_spec r p c r' N H).
  assert (NB : ~ below r c p) by (intro B; rewrite (sub_add_cycle r p c N B) in H; discriminate).
  intros [B|[[E|B1] [E'|B2]]].
  - exact (I x B).
  - apply N. unfold same in *. congruence.
  - apply NB. apply (below_key r c c x p eq_refl E). exact B2.
  - apply NB. apply (below_key r x c p p E' eq_refl). exact B1.
  - apply NB. eauto.
Qed.

(** The empty table is an order, so every table built with [sub_add] from it is. *)
Lemma empty_order : transitive [] /\ irreflexive [].
Proof. split; intros a; unfold below, isin; cbn; discriminate. Qed.

(** * The source and the session *)

Theorem isolated_restores A r n (x : M A) s :
  match isolated r n x s with Ok _ s' | Fail _ s' => s_src s' = s_src s /\ s_sess s' = s_sess s end.
Proof.
  unfold isolated. destruct (x _) as [a s'|e s']; destruct s'; split; reflexivity.
Qed.

Theorem withSrc_restores A r (x : M A) s :
  match withSrc r x s with Ok _ s' | Fail _ s' => s_src s' = s_src s end.
Proof. unfold withSrc. destruct (x _) as [a s'|e s']; destruct s'; reflexivity. Qed.

(** Leaving the program and running out of the bound are never ignored. *)
Theorem tryOpt_fatal A (x : M A) s e s' :
  x s = Fail e s' -> is_fatal e = true -> tryOpt x s = Fail e s'.
Proof. intros H F. unfold tryOpt, catch, fmap, bind. rewrite H, F. reflexivity. Qed.
