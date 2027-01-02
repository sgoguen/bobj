(** The mutable state of the interpreter, and the monad that works on it.

    The record definitions come with one function [upd_f] that changes a
    field and one function [set_f] that replaces it. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util Names Float.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition TermId := nat.
Definition ModId := nat.
Definition ViewId := nat.

Inductive Head := HVar (v : Var) | HOp (o : Op).
Inductive TK := Kw | Ident | Int | Flt | Comment | Other | Eof.

(** Attributes of an operation, which can change after the operation was used. *)
Record OpAttr := mkAttr {
  a_assoc : bool;
  a_comm : bool;
  a_idem : bool;
  a_id : option Op;
  a_implicitId : option Op;
  a_prio : Z;
  a_behavioral : bool;
  a_gather : option (list string);
  a_strategy : option (list Z);
  a_info : string
}.
Definition upd_a_assoc (f : bool -> bool) (r : OpAttr) : OpAttr :=
  let 'mkAttr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkAttr (f x0) x1 x2 x3 x4 x5 x6 x7 x8 x9.
Definition upd_a_comm (f : bool -> bool) (r : OpAttr) : OpAttr :=
  let 'mkAttr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkAttr x0 (f x1) x2 x3 x4 x5 x6 x7 x8 x9.
Definition upd_a_idem (f : bool -> bool) (r : OpAttr) : OpAttr :=
  let 'mkAttr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkAttr x0 x1 (f x2) x3 x4 x5 x6 x7 x8 x9.
Definition upd_a_id (f : option Op -> option Op) (r : OpAttr) : OpAttr :=
  let 'mkAttr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkAttr x0 x1 x2 (f x3) x4 x5 x6 x7 x8 x9.
Definition upd_a_implicitId (f : option Op -> option Op) (r : OpAttr) : OpAttr :=
  let 'mkAttr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkAttr x0 x1 x2 x3 (f x4) x5 x6 x7 x8 x9.
Definition upd_a_prio (f : Z -> Z) (r : OpAttr) : OpAttr :=
  let 'mkAttr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkAttr x0 x1 x2 x3 x4 (f x5) x6 x7 x8 x9.
Definition upd_a_behavioral (f : bool -> bool) (r : OpAttr) : OpAttr :=
  let 'mkAttr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkAttr x0 x1 x2 x3 x4 x5 (f x6) x7 x8 x9.
Definition upd_a_gather (f : option (list string) -> option (list string)) (r : OpAttr) : OpAttr :=
  let 'mkAttr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkAttr x0 x1 x2 x3 x4 x5 x6 (f x7) x8 x9.
Definition upd_a_strategy (f : option (list Z) -> option (list Z)) (r : OpAttr) : OpAttr :=
  let 'mkAttr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkAttr x0 x1 x2 x3 x4 x5 x6 x7 (f x8) x9.
Definition upd_a_info (f : string -> string) (r : OpAttr) : OpAttr :=
  let 'mkAttr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkAttr x0 x1 x2 x3 x4 x5 x6 x7 x8 (f x9).
Definition set_a_assoc (x : bool) : OpAttr -> OpAttr := upd_a_assoc (fun _ => x).
Definition set_a_comm (x : bool) : OpAttr -> OpAttr := upd_a_comm (fun _ => x).
Definition set_a_idem (x : bool) : OpAttr -> OpAttr := upd_a_idem (fun _ => x).
Definition set_a_id (x : option Op) : OpAttr -> OpAttr := upd_a_id (fun _ => x).
Definition set_a_implicitId (x : option Op) : OpAttr -> OpAttr := upd_a_implicitId (fun _ => x).
Definition set_a_prio (x : Z) : OpAttr -> OpAttr := upd_a_prio (fun _ => x).
Definition set_a_behavioral (x : bool) : OpAttr -> OpAttr := upd_a_behavioral (fun _ => x).
Definition set_a_gather (x : option (list string)) : OpAttr -> OpAttr := upd_a_gather (fun _ => x).
Definition set_a_strategy (x : option (list Z)) : OpAttr -> OpAttr := upd_a_strategy (fun _ => x).
Definition set_a_info (x : string) : OpAttr -> OpAttr := upd_a_info (fun _ => x).

Record Equation := mkEqn {
  e_uid : nat;
  e_left : TermId;
  e_right : TermId;
  e_cond : option TermId;
  e_info : string;
  e_name : option string;
  e_home : string;  (** the module that declares it, and the line; for the browser version *)
  e_line : nat
}.
Definition upd_e_uid (f : nat -> nat) (r : Equation) : Equation :=
  let 'mkEqn x0 x1 x2 x3 x4 x5 x6 x7 := r in mkEqn (f x0) x1 x2 x3 x4 x5 x6 x7.
Definition upd_e_left (f : TermId -> TermId) (r : Equation) : Equation :=
  let 'mkEqn x0 x1 x2 x3 x4 x5 x6 x7 := r in mkEqn x0 (f x1) x2 x3 x4 x5 x6 x7.
Definition upd_e_right (f : TermId -> TermId) (r : Equation) : Equation :=
  let 'mkEqn x0 x1 x2 x3 x4 x5 x6 x7 := r in mkEqn x0 x1 (f x2) x3 x4 x5 x6 x7.
Definition upd_e_cond (f : option TermId -> option TermId) (r : Equation) : Equation :=
  let 'mkEqn x0 x1 x2 x3 x4 x5 x6 x7 := r in mkEqn x0 x1 x2 (f x3) x4 x5 x6 x7.
Definition upd_e_info (f : string -> string) (r : Equation) : Equation :=
  let 'mkEqn x0 x1 x2 x3 x4 x5 x6 x7 := r in mkEqn x0 x1 x2 x3 (f x4) x5 x6 x7.
Definition upd_e_name (f : option string -> option string) (r : Equation) : Equation :=
  let 'mkEqn x0 x1 x2 x3 x4 x5 x6 x7 := r in mkEqn x0 x1 x2 x3 x4 (f x5) x6 x7.
Definition upd_e_home (f : string -> string) (r : Equation) : Equation :=
  let 'mkEqn x0 x1 x2 x3 x4 x5 x6 x7 := r in mkEqn x0 x1 x2 x3 x4 x5 (f x6) x7.
Definition upd_e_line (f : nat -> nat) (r : Equation) : Equation :=
  let 'mkEqn x0 x1 x2 x3 x4 x5 x6 x7 := r in mkEqn x0 x1 x2 x3 x4 x5 x6 (f x7).
Definition set_e_uid (x : nat) : Equation -> Equation := upd_e_uid (fun _ => x).
Definition set_e_left (x : TermId) : Equation -> Equation := upd_e_left (fun _ => x).
Definition set_e_right (x : TermId) : Equation -> Equation := upd_e_right (fun _ => x).
Definition set_e_cond (x : option TermId) : Equation -> Equation := upd_e_cond (fun _ => x).
Definition set_e_info (x : string) : Equation -> Equation := upd_e_info (fun _ => x).
Definition set_e_name (x : option string) : Equation -> Equation := upd_e_name (fun _ => x).
Definition set_e_home (x : string) : Equation -> Equation := upd_e_home (fun _ => x).
Definition set_e_line (x : nat) : Equation -> Equation := upd_e_line (fun _ => x).

Record TermData := mkTerm {
  t_head : Head;
  t_subs : nat;  (** index of the (possibly shared) list of subterms *)
  t_retract : list (option Srt);
  t_sort : Srt;
  t_parent : option TermId;
  t_nocheck : bool;
  t_nogcheck : bool;
  t_hasRetract : bool;
  t_paren : bool;  (** the term was written between parentheses *)
  t_cond : option TermId;
  t_usedeq : option (list string);
  t_coindAssume : bool;
  t_changed : bool
}.
Definition upd_t_head (f : Head -> Head) (r : TermData) : TermData :=
  let 'mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 := r in mkTerm (f x0) x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12.
Definition upd_t_subs (f : nat -> nat) (r : TermData) : TermData :=
  let 'mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 := r in mkTerm x0 (f x1) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12.
Definition upd_t_retract (f : list (option Srt) -> list (option Srt)) (r : TermData) : TermData :=
  let 'mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 := r in mkTerm x0 x1 (f x2) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12.
Definition upd_t_sort (f : Srt -> Srt) (r : TermData) : TermData :=
  let 'mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 := r in mkTerm x0 x1 x2 (f x3) x4 x5 x6 x7 x8 x9 x10 x11 x12.
Definition upd_t_parent (f : option TermId -> option TermId) (r : TermData) : TermData :=
  let 'mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 := r in mkTerm x0 x1 x2 x3 (f x4) x5 x6 x7 x8 x9 x10 x11 x12.
Definition upd_t_nocheck (f : bool -> bool) (r : TermData) : TermData :=
  let 'mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 := r in mkTerm x0 x1 x2 x3 x4 (f x5) x6 x7 x8 x9 x10 x11 x12.
Definition upd_t_nogcheck (f : bool -> bool) (r : TermData) : TermData :=
  let 'mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 := r in mkTerm x0 x1 x2 x3 x4 x5 (f x6) x7 x8 x9 x10 x11 x12.
Definition upd_t_hasRetract (f : bool -> bool) (r : TermData) : TermData :=
  let 'mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 := r in mkTerm x0 x1 x2 x3 x4 x5 x6 (f x7) x8 x9 x10 x11 x12.
Definition upd_t_paren (f : bool -> bool) (r : TermData) : TermData :=
  let 'mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 := r in mkTerm x0 x1 x2 x3 x4 x5 x6 x7 (f x8) x9 x10 x11 x12.
Definition upd_t_cond (f : option TermId -> option TermId) (r : TermData) : TermData :=
  let 'mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 := r in mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 (f x9) x10 x11 x12.
Definition upd_t_usedeq (f : option (list string) -> option (list string)) (r : TermData) : TermData :=
  let 'mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 := r in mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 (f x10) x11 x12.
Definition upd_t_coindAssume (f : bool -> bool) (r : TermData) : TermData :=
  let 'mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 := r in mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (f x11) x12.
Definition upd_t_changed (f : bool -> bool) (r : TermData) : TermData :=
  let 'mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 := r in mkTerm x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (f x12).
Definition set_t_head (x : Head) : TermData -> TermData := upd_t_head (fun _ => x).
Definition set_t_subs (x : nat) : TermData -> TermData := upd_t_subs (fun _ => x).
Definition set_t_retract (x : list (option Srt)) : TermData -> TermData := upd_t_retract (fun _ => x).
Definition set_t_sort (x : Srt) : TermData -> TermData := upd_t_sort (fun _ => x).
Definition set_t_parent (x : option TermId) : TermData -> TermData := upd_t_parent (fun _ => x).
Definition set_t_nocheck (x : bool) : TermData -> TermData := upd_t_nocheck (fun _ => x).
Definition set_t_nogcheck (x : bool) : TermData -> TermData := upd_t_nogcheck (fun _ => x).
Definition set_t_hasRetract (x : bool) : TermData -> TermData := upd_t_hasRetract (fun _ => x).
Definition set_t_paren (x : bool) : TermData -> TermData := upd_t_paren (fun _ => x).
Definition set_t_cond (x : option TermId) : TermData -> TermData := upd_t_cond (fun _ => x).
Definition set_t_usedeq (x : option (list string)) : TermData -> TermData := upd_t_usedeq (fun _ => x).
Definition set_t_coindAssume (x : bool) : TermData -> TermData := upd_t_coindAssume (fun _ => x).
Definition set_t_changed (x : bool) : TermData -> TermData := upd_t_changed (fun _ => x).

Record ModData := mkMod {
  m_ty : nat;  (** 0: [obj] (initial), 1: [th] (loose), 2: [bth]/[dth] (behavioral) *)
  m_name : MName;
  m_sorts : list Srt;
  m_vars : list Var;
  m_subs : SubS;
  m_ops : list Op;
  m_tokens : list string;  (** longest first *)
  m_compat : SM.t nat;  (** operation key to pool of overloaded operations *)
  m_firsts : list string;
  m_lasts : list string;
  m_balanced : bool;
  m_qid : option (list Srt);  (** sorts of quoted identifiers *)
  m_params : nat;
  m_paraMods : list ModId;
  m_paraNames : list string;
  m_protects : list MName;
  m_extends : list MName;
  m_uses : list MName;
  m_bindings : option (list (MName * ModId));
  m_levels : option (list nat);
  m_mask : list Equation;
  m_eqs : list Equation;
  m_geqs : list Equation;  (** equations that are not used for rewriting *)
  m_view : option ViewId;
  m_props : list (string * string)
}.
Definition upd_m_ty (f : nat -> nat) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod (f x0) x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_name (f : MName -> MName) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 (f x1) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_sorts (f : list Srt -> list Srt) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 (f x2) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_vars (f : list Var -> list Var) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 (f x3) x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_subs (f : SubS -> SubS) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 (f x4) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_ops (f : list Op -> list Op) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 (f x5) x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_tokens (f : list string -> list string) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 (f x6) x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_compat (f : SM.t nat -> SM.t nat) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 (f x7) x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_firsts (f : list string -> list string) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 (f x8) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_lasts (f : list string -> list string) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 (f x9) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_balanced (f : bool -> bool) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 (f x10) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_qid (f : option (list Srt) -> option (list Srt)) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (f x11) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_params (f : nat -> nat) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (f x12) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_paraMods (f : list ModId -> list ModId) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (f x13) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_paraNames (f : list string -> list string) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 (f x14) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_protects (f : list MName -> list MName) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (f x15) x16 x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_extends (f : list MName -> list MName) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 (f x16) x17 x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_uses (f : list MName -> list MName) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 (f x17) x18 x19 x20 x21 x22 x23 x24.
Definition upd_m_bindings (f : option (list (MName * ModId)) -> option (list (MName * ModId))) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (f x18) x19 x20 x21 x22 x23 x24.
Definition upd_m_levels (f : option (list nat) -> option (list nat)) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (f x19) x20 x21 x22 x23 x24.
Definition upd_m_mask (f : list Equation -> list Equation) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (f x20) x21 x22 x23 x24.
Definition upd_m_eqs (f : list Equation -> list Equation) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (f x21) x22 x23 x24.
Definition upd_m_geqs (f : list Equation -> list Equation) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (f x22) x23 x24.
Definition upd_m_view (f : option ViewId -> option ViewId) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (f x23) x24.
Definition upd_m_props (f : list (string * string) -> list (string * string)) (r : ModData) : ModData :=
  let 'mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 := r in mkMod x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (f x24).
Definition set_m_ty (x : nat) : ModData -> ModData := upd_m_ty (fun _ => x).
Definition set_m_name (x : MName) : ModData -> ModData := upd_m_name (fun _ => x).
Definition set_m_sorts (x : list Srt) : ModData -> ModData := upd_m_sorts (fun _ => x).
Definition set_m_vars (x : list Var) : ModData -> ModData := upd_m_vars (fun _ => x).
Definition set_m_subs (x : SubS) : ModData -> ModData := upd_m_subs (fun _ => x).
Definition set_m_ops (x : list Op) : ModData -> ModData := upd_m_ops (fun _ => x).
Definition set_m_tokens (x : list string) : ModData -> ModData := upd_m_tokens (fun _ => x).
Definition set_m_compat (x : SM.t nat) : ModData -> ModData := upd_m_compat (fun _ => x).
Definition set_m_firsts (x : list string) : ModData -> ModData := upd_m_firsts (fun _ => x).
Definition set_m_lasts (x : list string) : ModData -> ModData := upd_m_lasts (fun _ => x).
Definition set_m_balanced (x : bool) : ModData -> ModData := upd_m_balanced (fun _ => x).
Definition set_m_qid (x : option (list Srt)) : ModData -> ModData := upd_m_qid (fun _ => x).
Definition set_m_params (x : nat) : ModData -> ModData := upd_m_params (fun _ => x).
Definition set_m_paraMods (x : list ModId) : ModData -> ModData := upd_m_paraMods (fun _ => x).
Definition set_m_paraNames (x : list string) : ModData -> ModData := upd_m_paraNames (fun _ => x).
Definition set_m_protects (x : list MName) : ModData -> ModData := upd_m_protects (fun _ => x).
Definition set_m_extends (x : list MName) : ModData -> ModData := upd_m_extends (fun _ => x).
Definition set_m_uses (x : list MName) : ModData -> ModData := upd_m_uses (fun _ => x).
Definition set_m_bindings (x : option (list (MName * ModId))) : ModData -> ModData := upd_m_bindings (fun _ => x).
Definition set_m_levels (x : option (list nat)) : ModData -> ModData := upd_m_levels (fun _ => x).
Definition set_m_mask (x : list Equation) : ModData -> ModData := upd_m_mask (fun _ => x).
Definition set_m_eqs (x : list Equation) : ModData -> ModData := upd_m_eqs (fun _ => x).
Definition set_m_geqs (x : list Equation) : ModData -> ModData := upd_m_geqs (fun _ => x).
Definition set_m_view (x : option ViewId) : ModData -> ModData := upd_m_view (fun _ => x).
Definition set_m_props (x : list (string * string)) : ModData -> ModData := upd_m_props (fun _ => x).

Record ViewData := mkView {
  v_morphism : bool;
  v_name : string;
  v_main : option ModId;
  v_source : ModId;
  v_target : ModId;
  v_smodule : ModId;
  v_tmodule : ModId;
  v_sortMap : list (Srt * Srt);
  v_opMap : list (Op * Op);
  v_varMap : list (Var * Var);
  v_trans : list (TermId * TermId);
  v_allowSortDef : bool;
  v_views : list ViewId;
  v_recSorts : list (Srt * Srt);  (** the map as given by the user, for printing *)
  v_recOps : list (Op * Op);
  v_recTerms : list (TermId * TermId)
}.
Definition upd_v_morphism (f : bool -> bool) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView (f x0) x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15.
Definition upd_v_name (f : string -> string) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView x0 (f x1) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15.
Definition upd_v_main (f : option ModId -> option ModId) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView x0 x1 (f x2) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15.
Definition upd_v_source (f : ModId -> ModId) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView x0 x1 x2 (f x3) x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15.
Definition upd_v_target (f : ModId -> ModId) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView x0 x1 x2 x3 (f x4) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15.
Definition upd_v_smodule (f : ModId -> ModId) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView x0 x1 x2 x3 x4 (f x5) x6 x7 x8 x9 x10 x11 x12 x13 x14 x15.
Definition upd_v_tmodule (f : ModId -> ModId) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView x0 x1 x2 x3 x4 x5 (f x6) x7 x8 x9 x10 x11 x12 x13 x14 x15.
Definition upd_v_sortMap (f : list (Srt * Srt) -> list (Srt * Srt)) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView x0 x1 x2 x3 x4 x5 x6 (f x7) x8 x9 x10 x11 x12 x13 x14 x15.
Definition upd_v_opMap (f : list (Op * Op) -> list (Op * Op)) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView x0 x1 x2 x3 x4 x5 x6 x7 (f x8) x9 x10 x11 x12 x13 x14 x15.
Definition upd_v_varMap (f : list (Var * Var) -> list (Var * Var)) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 (f x9) x10 x11 x12 x13 x14 x15.
Definition upd_v_trans (f : list (TermId * TermId) -> list (TermId * TermId)) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 (f x10) x11 x12 x13 x14 x15.
Definition upd_v_allowSortDef (f : bool -> bool) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (f x11) x12 x13 x14 x15.
Definition upd_v_views (f : list ViewId -> list ViewId) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (f x12) x13 x14 x15.
Definition upd_v_recSorts (f : list (Srt * Srt) -> list (Srt * Srt)) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (f x13) x14 x15.
Definition upd_v_recOps (f : list (Op * Op) -> list (Op * Op)) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 (f x14) x15.
Definition upd_v_recTerms (f : list (TermId * TermId) -> list (TermId * TermId)) (r : ViewData) : ViewData :=
  let 'mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 := r in mkView x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (f x15).
Definition set_v_morphism (x : bool) : ViewData -> ViewData := upd_v_morphism (fun _ => x).
Definition set_v_name (x : string) : ViewData -> ViewData := upd_v_name (fun _ => x).
Definition set_v_main (x : option ModId) : ViewData -> ViewData := upd_v_main (fun _ => x).
Definition set_v_source (x : ModId) : ViewData -> ViewData := upd_v_source (fun _ => x).
Definition set_v_target (x : ModId) : ViewData -> ViewData := upd_v_target (fun _ => x).
Definition set_v_smodule (x : ModId) : ViewData -> ViewData := upd_v_smodule (fun _ => x).
Definition set_v_tmodule (x : ModId) : ViewData -> ViewData := upd_v_tmodule (fun _ => x).
Definition set_v_sortMap (x : list (Srt * Srt)) : ViewData -> ViewData := upd_v_sortMap (fun _ => x).
Definition set_v_opMap (x : list (Op * Op)) : ViewData -> ViewData := upd_v_opMap (fun _ => x).
Definition set_v_varMap (x : list (Var * Var)) : ViewData -> ViewData := upd_v_varMap (fun _ => x).
Definition set_v_trans (x : list (TermId * TermId)) : ViewData -> ViewData := upd_v_trans (fun _ => x).
Definition set_v_allowSortDef (x : bool) : ViewData -> ViewData := upd_v_allowSortDef (fun _ => x).
Definition set_v_views (x : list ViewId) : ViewData -> ViewData := upd_v_views (fun _ => x).
Definition set_v_recSorts (x : list (Srt * Srt)) : ViewData -> ViewData := upd_v_recSorts (fun _ => x).
Definition set_v_recOps (x : list (Op * Op)) : ViewData -> ViewData := upd_v_recOps (fun _ => x).
Definition set_v_recTerms (x : list (TermId * TermId)) : ViewData -> ViewData := upd_v_recTerms (fun _ => x).

Record Statics := mkStatics {
  x_trace : bool;
  x_turnoff2Eq : bool;
  x_turnoff3Eq : bool;
  x_showRetract : bool;
  x_depth : nat;
  x_nonterm : bool;  (** a rewrite was undone to end a loop *)
  x_maxDepth : nat;  (** how deep reductions may be nested *)
  x_fuel : nat;  (** how many rewrites one command may do; 0 for no limit *)
  x_rewrites : nat
}.
Definition upd_x_trace (f : bool -> bool) (r : Statics) : Statics :=
  let 'mkStatics x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkStatics (f x0) x1 x2 x3 x4 x5 x6 x7 x8.
Definition upd_x_turnoff2Eq (f : bool -> bool) (r : Statics) : Statics :=
  let 'mkStatics x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkStatics x0 (f x1) x2 x3 x4 x5 x6 x7 x8.
Definition upd_x_turnoff3Eq (f : bool -> bool) (r : Statics) : Statics :=
  let 'mkStatics x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkStatics x0 x1 (f x2) x3 x4 x5 x6 x7 x8.
Definition upd_x_showRetract (f : bool -> bool) (r : Statics) : Statics :=
  let 'mkStatics x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkStatics x0 x1 x2 (f x3) x4 x5 x6 x7 x8.
Definition upd_x_depth (f : nat -> nat) (r : Statics) : Statics :=
  let 'mkStatics x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkStatics x0 x1 x2 x3 (f x4) x5 x6 x7 x8.
Definition upd_x_nonterm (f : bool -> bool) (r : Statics) : Statics :=
  let 'mkStatics x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkStatics x0 x1 x2 x3 x4 (f x5) x6 x7 x8.
Definition upd_x_maxDepth (f : nat -> nat) (r : Statics) : Statics :=
  let 'mkStatics x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkStatics x0 x1 x2 x3 x4 x5 (f x6) x7 x8.
Definition upd_x_fuel (f : nat -> nat) (r : Statics) : Statics :=
  let 'mkStatics x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkStatics x0 x1 x2 x3 x4 x5 x6 (f x7) x8.
Definition upd_x_rewrites (f : nat -> nat) (r : Statics) : Statics :=
  let 'mkStatics x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkStatics x0 x1 x2 x3 x4 x5 x6 x7 (f x8).
Definition set_x_trace (x : bool) : Statics -> Statics := upd_x_trace (fun _ => x).
Definition set_x_turnoff2Eq (x : bool) : Statics -> Statics := upd_x_turnoff2Eq (fun _ => x).
Definition set_x_turnoff3Eq (x : bool) : Statics -> Statics := upd_x_turnoff3Eq (fun _ => x).
Definition set_x_showRetract (x : bool) : Statics -> Statics := upd_x_showRetract (fun _ => x).
Definition set_x_depth (x : nat) : Statics -> Statics := upd_x_depth (fun _ => x).
Definition set_x_nonterm (x : bool) : Statics -> Statics := upd_x_nonterm (fun _ => x).
Definition set_x_maxDepth (x : nat) : Statics -> Statics := upd_x_maxDepth (fun _ => x).
Definition set_x_fuel (x : nat) : Statics -> Statics := upd_x_fuel (fun _ => x).
Definition set_x_rewrites (x : nat) : Statics -> Statics := upd_x_rewrites (fun _ => x).

(** Modules that Java creates once, as static fields. *)
Record Builtin := mkBuiltin {
  b_bool : ModId;
  b_intOps : SM.t nat;  (** positions of the operations in [INT] and [FLOAT] *)
  b_floatOps : SM.t nat
}.

Record Token := mkToken {
  k_kind : TK;
  k_image : string;
  k_line : nat;
  k_col : nat;
  k_endLine : nat;
  k_endCol : nat;
  k_start : nat;  (** from here up to there in the text, in bytes *)
  k_stop : nat
}.
Definition upd_k_kind (f : TK -> TK) (r : Token) : Token :=
  let 'mkToken x0 x1 x2 x3 x4 x5 x6 x7 := r in mkToken (f x0) x1 x2 x3 x4 x5 x6 x7.
Definition upd_k_image (f : string -> string) (r : Token) : Token :=
  let 'mkToken x0 x1 x2 x3 x4 x5 x6 x7 := r in mkToken x0 (f x1) x2 x3 x4 x5 x6 x7.
Definition upd_k_line (f : nat -> nat) (r : Token) : Token :=
  let 'mkToken x0 x1 x2 x3 x4 x5 x6 x7 := r in mkToken x0 x1 (f x2) x3 x4 x5 x6 x7.
Definition upd_k_col (f : nat -> nat) (r : Token) : Token :=
  let 'mkToken x0 x1 x2 x3 x4 x5 x6 x7 := r in mkToken x0 x1 x2 (f x3) x4 x5 x6 x7.
Definition upd_k_endLine (f : nat -> nat) (r : Token) : Token :=
  let 'mkToken x0 x1 x2 x3 x4 x5 x6 x7 := r in mkToken x0 x1 x2 x3 (f x4) x5 x6 x7.
Definition upd_k_endCol (f : nat -> nat) (r : Token) : Token :=
  let 'mkToken x0 x1 x2 x3 x4 x5 x6 x7 := r in mkToken x0 x1 x2 x3 x4 (f x5) x6 x7.
Definition upd_k_start (f : nat -> nat) (r : Token) : Token :=
  let 'mkToken x0 x1 x2 x3 x4 x5 x6 x7 := r in mkToken x0 x1 x2 x3 x4 x5 (f x6) x7.
Definition upd_k_stop (f : nat -> nat) (r : Token) : Token :=
  let 'mkToken x0 x1 x2 x3 x4 x5 x6 x7 := r in mkToken x0 x1 x2 x3 x4 x5 x6 (f x7).
Definition set_k_kind (x : TK) : Token -> Token := upd_k_kind (fun _ => x).
Definition set_k_image (x : string) : Token -> Token := upd_k_image (fun _ => x).
Definition set_k_line (x : nat) : Token -> Token := upd_k_line (fun _ => x).
Definition set_k_col (x : nat) : Token -> Token := upd_k_col (fun _ => x).
Definition set_k_endLine (x : nat) : Token -> Token := upd_k_endLine (fun _ => x).
Definition set_k_endCol (x : nat) : Token -> Token := upd_k_endCol (fun _ => x).
Definition set_k_start (x : nat) : Token -> Token := upd_k_start (fun _ => x).
Definition set_k_stop (x : nat) : Token -> Token := upd_k_stop (fun _ => x).

(** A source of commands, with the tokens that were read ahead. *)
Record Src := mkSrc {
  r_buf : string;
  r_pos : nat;
  r_line : nat;
  r_col : nat;  (** column of the last character read *)
  r_more : bool;  (** continues with the lines of standard input *)
  r_toks : arr Token;
  r_cur : nat;
  r_file : bool  (** reading from a file rather than the keyboard *)
}.
Definition upd_r_buf (f : string -> string) (r : Src) : Src :=
  let 'mkSrc x0 x1 x2 x3 x4 x5 x6 x7 := r in mkSrc (f x0) x1 x2 x3 x4 x5 x6 x7.
Definition upd_r_pos (f : nat -> nat) (r : Src) : Src :=
  let 'mkSrc x0 x1 x2 x3 x4 x5 x6 x7 := r in mkSrc x0 (f x1) x2 x3 x4 x5 x6 x7.
Definition upd_r_line (f : nat -> nat) (r : Src) : Src :=
  let 'mkSrc x0 x1 x2 x3 x4 x5 x6 x7 := r in mkSrc x0 x1 (f x2) x3 x4 x5 x6 x7.
Definition upd_r_col (f : nat -> nat) (r : Src) : Src :=
  let 'mkSrc x0 x1 x2 x3 x4 x5 x6 x7 := r in mkSrc x0 x1 x2 (f x3) x4 x5 x6 x7.
Definition upd_r_more (f : bool -> bool) (r : Src) : Src :=
  let 'mkSrc x0 x1 x2 x3 x4 x5 x6 x7 := r in mkSrc x0 x1 x2 x3 (f x4) x5 x6 x7.
Definition upd_r_toks (f : arr Token -> arr Token) (r : Src) : Src :=
  let 'mkSrc x0 x1 x2 x3 x4 x5 x6 x7 := r in mkSrc x0 x1 x2 x3 x4 (f x5) x6 x7.
Definition upd_r_cur (f : nat -> nat) (r : Src) : Src :=
  let 'mkSrc x0 x1 x2 x3 x4 x5 x6 x7 := r in mkSrc x0 x1 x2 x3 x4 x5 (f x6) x7.
Definition upd_r_file (f : bool -> bool) (r : Src) : Src :=
  let 'mkSrc x0 x1 x2 x3 x4 x5 x6 x7 := r in mkSrc x0 x1 x2 x3 x4 x5 x6 (f x7).
Definition set_r_buf (x : string) : Src -> Src := upd_r_buf (fun _ => x).
Definition set_r_pos (x : nat) : Src -> Src := upd_r_pos (fun _ => x).
Definition set_r_line (x : nat) : Src -> Src := upd_r_line (fun _ => x).
Definition set_r_col (x : nat) : Src -> Src := upd_r_col (fun _ => x).
Definition set_r_more (x : bool) : Src -> Src := upd_r_more (fun _ => x).
Definition set_r_toks (x : arr Token) : Src -> Src := upd_r_toks (fun _ => x).
Definition set_r_cur (x : nat) : Src -> Src := upd_r_cur (fun _ => x).
Definition set_r_file (x : bool) : Src -> Src := upd_r_file (fun _ => x).

Record Session := mkSession {
  n_cur : option ModId;
  n_dyn : option ModId;  (** the open module *)
  n_last : option ModId;
  n_term : option TermId;
  n_stack : list TermId;
  n_views : list (string * ViewId);
  n_para : list (string * ModId);  (** parameters of the module that is being read *)
  n_cobasisUpdated : bool;
  n_trace : bool;
  n_boolInclude : bool;
  n_time : Z;
  n_timeChecked : bool;
  n_dir : string;
  n_files : bool  (** there are files to read *)
}.
Definition upd_n_cur (f : option ModId -> option ModId) (r : Session) : Session :=
  let 'mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 := r in mkSession (f x0) x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13.
Definition upd_n_dyn (f : option ModId -> option ModId) (r : Session) : Session :=
  let 'mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 := r in mkSession x0 (f x1) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13.
Definition upd_n_last (f : option ModId -> option ModId) (r : Session) : Session :=
  let 'mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 := r in mkSession x0 x1 (f x2) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13.
Definition upd_n_term (f : option TermId -> option TermId) (r : Session) : Session :=
  let 'mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 := r in mkSession x0 x1 x2 (f x3) x4 x5 x6 x7 x8 x9 x10 x11 x12 x13.
Definition upd_n_stack (f : list TermId -> list TermId) (r : Session) : Session :=
  let 'mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 := r in mkSession x0 x1 x2 x3 (f x4) x5 x6 x7 x8 x9 x10 x11 x12 x13.
Definition upd_n_views (f : list (string * ViewId) -> list (string * ViewId)) (r : Session) : Session :=
  let 'mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 := r in mkSession x0 x1 x2 x3 x4 (f x5) x6 x7 x8 x9 x10 x11 x12 x13.
Definition upd_n_para (f : list (string * ModId) -> list (string * ModId)) (r : Session) : Session :=
  let 'mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 := r in mkSession x0 x1 x2 x3 x4 x5 (f x6) x7 x8 x9 x10 x11 x12 x13.
Definition upd_n_cobasisUpdated (f : bool -> bool) (r : Session) : Session :=
  let 'mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 := r in mkSession x0 x1 x2 x3 x4 x5 x6 (f x7) x8 x9 x10 x11 x12 x13.
Definition upd_n_trace (f : bool -> bool) (r : Session) : Session :=
  let 'mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 := r in mkSession x0 x1 x2 x3 x4 x5 x6 x7 (f x8) x9 x10 x11 x12 x13.
Definition upd_n_boolInclude (f : bool -> bool) (r : Session) : Session :=
  let 'mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 := r in mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 (f x9) x10 x11 x12 x13.
Definition upd_n_time (f : Z -> Z) (r : Session) : Session :=
  let 'mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 := r in mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 (f x10) x11 x12 x13.
Definition upd_n_timeChecked (f : bool -> bool) (r : Session) : Session :=
  let 'mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 := r in mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (f x11) x12 x13.
Definition upd_n_dir (f : string -> string) (r : Session) : Session :=
  let 'mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 := r in mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (f x12) x13.
Definition upd_n_files (f : bool -> bool) (r : Session) : Session :=
  let 'mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 := r in mkSession x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (f x13).
Definition set_n_cur (x : option ModId) : Session -> Session := upd_n_cur (fun _ => x).
Definition set_n_dyn (x : option ModId) : Session -> Session := upd_n_dyn (fun _ => x).
Definition set_n_last (x : option ModId) : Session -> Session := upd_n_last (fun _ => x).
Definition set_n_term (x : option TermId) : Session -> Session := upd_n_term (fun _ => x).
Definition set_n_stack (x : list TermId) : Session -> Session := upd_n_stack (fun _ => x).
Definition set_n_views (x : list (string * ViewId)) : Session -> Session := upd_n_views (fun _ => x).
Definition set_n_para (x : list (string * ModId)) : Session -> Session := upd_n_para (fun _ => x).
Definition set_n_cobasisUpdated (x : bool) : Session -> Session := upd_n_cobasisUpdated (fun _ => x).
Definition set_n_trace (x : bool) : Session -> Session := upd_n_trace (fun _ => x).
Definition set_n_boolInclude (x : bool) : Session -> Session := upd_n_boolInclude (fun _ => x).
Definition set_n_time (x : Z) : Session -> Session := upd_n_time (fun _ => x).
Definition set_n_timeChecked (x : bool) : Session -> Session := upd_n_timeChecked (fun _ => x).
Definition set_n_dir (x : string) : Session -> Session := upd_n_dir (fun _ => x).
Definition set_n_files (x : bool) : Session -> Session := upd_n_files (fun _ => x).

(** What the interpreter needs from outside.  These are functions, so the model assumes that files do not change while it runs; the line, clock and output functions get a counter. *)
Record Host := mkHost {
  h_read : string -> option string;  (** the contents of a regular file *)
  h_isDir : string -> bool;
  h_list : string -> option (list string);
  h_line : nat -> option string;  (** the n-th line of standard input *)
  h_clock : nat -> Z;  (** milliseconds, at the n-th look *)
  h_emit : nat -> string -> nat;  (** print; gives the next counter *)
  h_floats : FloatExt
}.

(** What the browser version records.  Nothing is recorded, and the results
    are the same, unless [c_on] is set. *)

(** One rewrite.  What was done on the way to its result follows it, one
    level deeper. *)
Record RecNode := mkNode {
  d_depth : nat;
  d_kind : string;  (** "eq": an equation; "compare": [==] and [=/=]; "builtin"; "seen": a result from earlier in the same command *)
  d_term : string;
  d_eqn : option Equation;
  d_text : string;  (** the equation *)
  d_binds : list (string * string);
  d_right : string;  (** the right side with the bindings *)
  d_result : string;
  d_whole : string  (** the expression around it afterwards *)
}.
Definition upd_d_depth (f : nat -> nat) (r : RecNode) : RecNode :=
  let 'mkNode x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkNode (f x0) x1 x2 x3 x4 x5 x6 x7 x8.
Definition upd_d_kind (f : string -> string) (r : RecNode) : RecNode :=
  let 'mkNode x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkNode x0 (f x1) x2 x3 x4 x5 x6 x7 x8.
Definition upd_d_term (f : string -> string) (r : RecNode) : RecNode :=
  let 'mkNode x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkNode x0 x1 (f x2) x3 x4 x5 x6 x7 x8.
Definition upd_d_eqn (f : option Equation -> option Equation) (r : RecNode) : RecNode :=
  let 'mkNode x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkNode x0 x1 x2 (f x3) x4 x5 x6 x7 x8.
Definition upd_d_text (f : string -> string) (r : RecNode) : RecNode :=
  let 'mkNode x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkNode x0 x1 x2 x3 (f x4) x5 x6 x7 x8.
Definition upd_d_binds (f : list (string * string) -> list (string * string)) (r : RecNode) : RecNode :=
  let 'mkNode x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkNode x0 x1 x2 x3 x4 (f x5) x6 x7 x8.
Definition upd_d_right (f : string -> string) (r : RecNode) : RecNode :=
  let 'mkNode x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkNode x0 x1 x2 x3 x4 x5 (f x6) x7 x8.
Definition upd_d_result (f : string -> string) (r : RecNode) : RecNode :=
  let 'mkNode x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkNode x0 x1 x2 x3 x4 x5 x6 (f x7) x8.
Definition upd_d_whole (f : string -> string) (r : RecNode) : RecNode :=
  let 'mkNode x0 x1 x2 x3 x4 x5 x6 x7 x8 := r in mkNode x0 x1 x2 x3 x4 x5 x6 x7 (f x8).
Definition set_d_depth (x : nat) : RecNode -> RecNode := upd_d_depth (fun _ => x).
Definition set_d_kind (x : string) : RecNode -> RecNode := upd_d_kind (fun _ => x).
Definition set_d_term (x : string) : RecNode -> RecNode := upd_d_term (fun _ => x).
Definition set_d_eqn (x : option Equation) : RecNode -> RecNode := upd_d_eqn (fun _ => x).
Definition set_d_text (x : string) : RecNode -> RecNode := upd_d_text (fun _ => x).
Definition set_d_binds (x : list (string * string)) : RecNode -> RecNode := upd_d_binds (fun _ => x).
Definition set_d_right (x : string) : RecNode -> RecNode := upd_d_right (fun _ => x).
Definition set_d_result (x : string) : RecNode -> RecNode := upd_d_result (fun _ => x).
Definition set_d_whole (x : string) : RecNode -> RecNode := upd_d_whole (fun _ => x).

(** One instantiation of a parameterized module. *)
Record RecInst := mkInst {
  i_depth : nat;
  i_generic : ModId;
  i_result : ModId;
  i_names : list string;
  i_args : list ModId;
  i_parts : list (MName * (ViewId * ModId))  (** the modules that it imports: how the name was written, the view from the general to the special one, the result *)
}.

Record Recorder := mkRecorder {
  c_on : bool;
  c_depth : nat;
  c_full : bool;  (** there were more than [rec_limit] rewrites *)
  c_nodes : arr RecNode;
  c_closed : option nat;  (** the rewrite that was finished last *)
  c_instDepth : nat;
  c_quiet : nat;
  c_insts : list RecInst;  (** last first *)
  c_given : list (ViewId * (nat * (nat * nat)));  (** how much of a view was written down: sorts, operations, terms *)
  c_log : string  (** the trace of [cred] *)
}.
Definition upd_c_on (f : bool -> bool) (r : Recorder) : Recorder :=
  let 'mkRecorder x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkRecorder (f x0) x1 x2 x3 x4 x5 x6 x7 x8 x9.
Definition upd_c_depth (f : nat -> nat) (r : Recorder) : Recorder :=
  let 'mkRecorder x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkRecorder x0 (f x1) x2 x3 x4 x5 x6 x7 x8 x9.
Definition upd_c_full (f : bool -> bool) (r : Recorder) : Recorder :=
  let 'mkRecorder x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkRecorder x0 x1 (f x2) x3 x4 x5 x6 x7 x8 x9.
Definition upd_c_nodes (f : arr RecNode -> arr RecNode) (r : Recorder) : Recorder :=
  let 'mkRecorder x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkRecorder x0 x1 x2 (f x3) x4 x5 x6 x7 x8 x9.
Definition upd_c_closed (f : option nat -> option nat) (r : Recorder) : Recorder :=
  let 'mkRecorder x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkRecorder x0 x1 x2 x3 (f x4) x5 x6 x7 x8 x9.
Definition upd_c_instDepth (f : nat -> nat) (r : Recorder) : Recorder :=
  let 'mkRecorder x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkRecorder x0 x1 x2 x3 x4 (f x5) x6 x7 x8 x9.
Definition upd_c_quiet (f : nat -> nat) (r : Recorder) : Recorder :=
  let 'mkRecorder x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkRecorder x0 x1 x2 x3 x4 x5 (f x6) x7 x8 x9.
Definition upd_c_insts (f : list RecInst -> list RecInst) (r : Recorder) : Recorder :=
  let 'mkRecorder x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkRecorder x0 x1 x2 x3 x4 x5 x6 (f x7) x8 x9.
Definition upd_c_given (f : list (ViewId * (nat * (nat * nat))) -> list (ViewId * (nat * (nat * nat)))) (r : Recorder) : Recorder :=
  let 'mkRecorder x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkRecorder x0 x1 x2 x3 x4 x5 x6 x7 (f x8) x9.
Definition upd_c_log (f : string -> string) (r : Recorder) : Recorder :=
  let 'mkRecorder x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 := r in mkRecorder x0 x1 x2 x3 x4 x5 x6 x7 x8 (f x9).
Definition set_c_on (x : bool) : Recorder -> Recorder := upd_c_on (fun _ => x).
Definition set_c_depth (x : nat) : Recorder -> Recorder := upd_c_depth (fun _ => x).
Definition set_c_full (x : bool) : Recorder -> Recorder := upd_c_full (fun _ => x).
Definition set_c_nodes (x : arr RecNode) : Recorder -> Recorder := upd_c_nodes (fun _ => x).
Definition set_c_closed (x : option nat) : Recorder -> Recorder := upd_c_closed (fun _ => x).
Definition set_c_instDepth (x : nat) : Recorder -> Recorder := upd_c_instDepth (fun _ => x).
Definition set_c_quiet (x : nat) : Recorder -> Recorder := upd_c_quiet (fun _ => x).
Definition set_c_insts (x : list RecInst) : Recorder -> Recorder := upd_c_insts (fun _ => x).
Definition set_c_given (x : list (ViewId * (nat * (nat * nat)))) : Recorder -> Recorder := upd_c_given (fun _ => x).
Definition set_c_log (x : string) : Recorder -> Recorder := upd_c_log (fun _ => x).

Record State := mkState {
  s_uid : nat;
  s_attrs : arr OpAttr;
  s_terms : arr TermData;
  s_subs : arr (list TermId);
  s_mods : arr ModData;
  s_views : arr ViewData;
  s_pools : arr (list Op);
  s_envs : arr (list (MName * ModId));  (** bindings that change while an instance is built *)
  s_st : Statics;
  s_builtin : Builtin;
  s_pool : list (MName * ModId);  (** the modules that have been defined *)
  s_out : list string;  (** output since the last flush, last first *)
  s_cache : SM.t TermId;  (** results of the last reductions, by text *)
  s_cacheSize : nat;
  s_steps : list (string * string);  (** the last rewrite steps as texts, to notice [a -> b -> a] *)
  s_src : Src;
  s_sess : Session;
  s_lines : nat;  (** counters for [Host] *)
  s_ticks : nat;
  s_flushes : nat;
  s_host : Host;
  s_gas : nat;  (** bound for recursion whose end is not proved *)
  s_rec : Recorder
}.
Definition upd_s_uid (f : nat -> nat) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState (f x0) x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_attrs (f : arr OpAttr -> arr OpAttr) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 (f x1) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_terms (f : arr TermData -> arr TermData) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 (f x2) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_subs (f : arr (list TermId) -> arr (list TermId)) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 (f x3) x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_mods (f : arr ModData -> arr ModData) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 (f x4) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_views (f : arr ViewData -> arr ViewData) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 (f x5) x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_pools (f : arr (list Op) -> arr (list Op)) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 (f x6) x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_envs (f : arr (list (MName * ModId)) -> arr (list (MName * ModId))) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 (f x7) x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_st (f : Statics -> Statics) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 x7 (f x8) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_builtin (f : Builtin -> Builtin) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 (f x9) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_pool (f : list (MName * ModId) -> list (MName * ModId)) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 (f x10) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_out (f : list string -> list string) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (f x11) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_cache (f : SM.t TermId -> SM.t TermId) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (f x12) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_cacheSize (f : nat -> nat) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (f x13) x14 x15 x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_steps (f : list (string * string) -> list (string * string)) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 (f x14) x15 x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_src (f : Src -> Src) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (f x15) x16 x17 x18 x19 x20 x21 x22.
Definition upd_s_sess (f : Session -> Session) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 (f x16) x17 x18 x19 x20 x21 x22.
Definition upd_s_lines (f : nat -> nat) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 (f x17) x18 x19 x20 x21 x22.
Definition upd_s_ticks (f : nat -> nat) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (f x18) x19 x20 x21 x22.
Definition upd_s_flushes (f : nat -> nat) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (f x19) x20 x21 x22.
Definition upd_s_host (f : Host -> Host) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (f x20) x21 x22.
Definition upd_s_gas (f : nat -> nat) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (f x21) x22.
Definition upd_s_rec (f : Recorder -> Recorder) (r : State) : State :=
  let 'mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 := r in mkState x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (f x22).
Definition set_s_uid (x : nat) : State -> State := upd_s_uid (fun _ => x).
Definition set_s_attrs (x : arr OpAttr) : State -> State := upd_s_attrs (fun _ => x).
Definition set_s_terms (x : arr TermData) : State -> State := upd_s_terms (fun _ => x).
Definition set_s_subs (x : arr (list TermId)) : State -> State := upd_s_subs (fun _ => x).
Definition set_s_mods (x : arr ModData) : State -> State := upd_s_mods (fun _ => x).
Definition set_s_views (x : arr ViewData) : State -> State := upd_s_views (fun _ => x).
Definition set_s_pools (x : arr (list Op)) : State -> State := upd_s_pools (fun _ => x).
Definition set_s_envs (x : arr (list (MName * ModId))) : State -> State := upd_s_envs (fun _ => x).
Definition set_s_st (x : Statics) : State -> State := upd_s_st (fun _ => x).
Definition set_s_builtin (x : Builtin) : State -> State := upd_s_builtin (fun _ => x).
Definition set_s_pool (x : list (MName * ModId)) : State -> State := upd_s_pool (fun _ => x).
Definition set_s_out (x : list string) : State -> State := upd_s_out (fun _ => x).
Definition set_s_cache (x : SM.t TermId) : State -> State := upd_s_cache (fun _ => x).
Definition set_s_cacheSize (x : nat) : State -> State := upd_s_cacheSize (fun _ => x).
Definition set_s_steps (x : list (string * string)) : State -> State := upd_s_steps (fun _ => x).
Definition set_s_src (x : Src) : State -> State := upd_s_src (fun _ => x).
Definition set_s_sess (x : Session) : State -> State := upd_s_sess (fun _ => x).
Definition set_s_lines (x : nat) : State -> State := upd_s_lines (fun _ => x).
Definition set_s_ticks (x : nat) : State -> State := upd_s_ticks (fun _ => x).
Definition set_s_flushes (x : nat) : State -> State := upd_s_flushes (fun _ => x).
Definition set_s_host (x : Host) : State -> State := upd_s_host (fun _ => x).
Definition set_s_gas (x : nat) : State -> State := upd_s_gas (fun _ => x).
Definition set_s_rec (x : Recorder) : State -> State := upd_s_rec (fun _ => x).

#[global] Instance inh_attr : Inh OpAttr :=
  mkAttr false false false None None 0%Z true None None "".
#[global] Instance inh_eqn : Inh Equation := mkEqn 0 0 0 None "" None "" 0.
#[global] Instance inh_term : Inh TermData :=
  mkTerm (HOp inh) 0 [] inh None false false false false None None false false.
#[global] Instance inh_mod : Inh ModData :=
  mkMod 0 inh [] [] [] [] ["="] (SM.empty _) ["("] [")"] true None 0 [] [] [] [] [] None None
    [] [] [] None [].
#[global] Instance inh_view : Inh ViewData :=
  mkView false "" None 0 0 0 0 [] [] [] [] true [] [] [] [].
#[global] Instance inh_token : Inh Token := mkToken Kw "" 1 0 0 0 0 0.
Definition new_src (text : string) (file more : bool) : Src :=
  mkSrc text 0 1 0 more arr_empty 0 file.
Definition new_session : Session :=
  mkSession None None None None [] [] [] true false true 0%Z false "." true.

Definition rec_limit : nat := 400.
Definition new_recorder (on : bool) : Recorder := mkRecorder on 0 false arr_empty None 0 0 [] [] "".

Definition init_state (h : Host) (gas maxDepth : nat) (dir : string) : State :=
  mkState 0 arr_empty arr_empty (arr_push arr_empty []) arr_empty arr_empty arr_empty arr_empty
    (mkStatics false false false true 0 false maxDepth 0 0) (mkBuiltin 0 (SM.empty _) (SM.empty _))
    [] [] (SM.empty _) 0 [] (new_src "" false true) (set_n_dir dir new_session) 0 0 0 h gas (new_recorder false).

(** * The monad

    An error keeps the changes that were made before it. *)

Inductive ErrKind := ETerm | ESig | EView | EParse | EMod | EOverflow | EQuit.
Record Err := mkErr { er_kind : ErrKind; er_msg : string; er_count : nat }.

Inductive Res (A : Type) := Ok (a : A) (s : State) | Fail (e : Err) (s : State).
Arguments Ok {A}. Arguments Fail {A}.
Definition M (A : Type) := State -> Res A.

Definition ret {A} (a : A) : M A := fun s => Ok a s.
Definition bind {A B} (x : M A) (f : A -> M B) : M B :=
  fun s => match x s with Ok a s => f a s | Fail e s => Fail e s end.
Definition throw {A} (e : Err) : M A := fun s => Fail e s.
Definition fail {A} (k : ErrKind) (msg : string) : M A := throw (mkErr k msg 0).

Declare Scope monad_scope.
Delimit Scope monad_scope with monad.
Notation "'let*' x := e 'in' k" := (bind e (fun x => k))
  (at level 10, x pattern, e at level 200, k at level 200) : monad_scope.
Notation "e ;; k" := (bind e (fun _ => k))
  (at level 100, k at level 200, right associativity) : monad_scope.
#[global] Open Scope monad_scope.

Definition when (b : bool) (x : M unit) : M unit := if b then x else ret tt.
Definition fmap {A B} (f : A -> B) (x : M A) : M B := let* a := x in ret (f a).
Definition get : M State := fun s => Ok s s.
Definition gets {A} (f : State -> A) : M A := fun s => Ok (f s) s.
Definition modify (f : State -> State) : M unit := fun s => Ok tt (f s).

Definition is_fatal (e : Err) : bool :=
  match er_kind e with EQuit | EOverflow => true | _ => false end.
Definition is_kind_term (e : Err) : bool := match er_kind e with ETerm => true | _ => false end.
Definition catch {A} (x : M A) (h : Err -> M A) : M A :=
  fun s => match x s with Ok a s => Ok a s | Fail e s => h e s end.
(** Ignore every error but the fatal ones, as Java's [catch (Exception e) {}]. *)
Definition tryOpt {A} (x : M A) : M (option A) :=
  catch (fmap Some x) (fun e => if is_fatal e then throw e else ret None).
Definition succeeds {A} (x : M A) : M bool := fmap is_some (tryOpt x).
Definition attempt {A} (x : M A) : M unit := tryOpt x ;; ret tt.

Definition out_of_gas {A} : M A := fail EOverflow "stack overflow, there might have an infinite reduction.".
(** Run a function that recurses on a bound with the bound of the state. *)
Definition gassed {A} (f : nat -> M A) : M A := fun s => f (s_gas s) s.

(** ** Loops *)

Section Loops.
  Context {A B : Type}.
  Fixpoint mapM (f : A -> M B) (l : list A) : M (list B) :=
    match l with
    | [] => ret []
    | x :: l => let* y := f x in let* ys := mapM f l in ret (y :: ys)
    end.
  Fixpoint foldM (f : B -> A -> M B) (b : B) (l : list A) : M B :=
    match l with [] => ret b | x :: l => let* b := f b x in foldM f b l end.
  (** The first result. *)
  Fixpoint firstM (f : A -> M (option B)) (l : list A) : M (option B) :=
    match l with
    | [] => ret None
    | x :: l => let* r := f x in match r with Some _ => ret r | None => firstM f l end
    end.
End Loops.

Fixpoint iterM {A} (f : A -> M unit) (l : list A) : M unit :=
  match l with [] => ret tt | x :: l => f x ;; iterM f l end.
Fixpoint filterM {A} (f : A -> M bool) (l : list A) : M (list A) :=
  match l with
  | [] => ret []
  | x :: l => let* b := f x in let* r := filterM f l in ret (if (b : bool) then x :: r else r)
  end.
Fixpoint anyM {A} (f : A -> M bool) (l : list A) : M bool :=
  match l with
  | [] => ret false
  | x :: l => let* b := f x in if (b : bool) then ret true else anyM f l
  end.
Definition notM (x : M bool) : M bool := fmap negb x.
Fixpoint allM {A} (f : A -> M bool) (l : list A) : M bool :=
  match l with
  | [] => ret true
  | x :: l => let* b := f x in if (b : bool) then allM f l else ret false
  end.
Fixpoint findIdxM {A} (f : A -> M bool) (l : list A) : M (option nat) :=
  match l with
  | [] => ret None
  | x :: l => let* b := f x in
              if (b : bool) then ret (Some 0) else fmap (option_map S) (findIdxM f l)
  end.
Definition omapM {A B} (f : A -> M B) (o : option A) : M (option B) :=
  match o with Some x => fmap Some (f x) | None => ret None end.
Definition andM (a b : M bool) : M bool := let* x := a in if (x : bool) then b else ret false.
Definition orM (a b : M bool) : M bool := let* x := a in if (x : bool) then ret true else b.

(** A loop that can end early. *)
Inductive Step (B C : Type) := Next (b : B) | Done (c : C).
Arguments Next {B C}. Arguments Done {B C}.
Fixpoint loopM {A B C} (f : B -> A -> M (Step B C)) (b : B) (l : list A) : M (Step B C) :=
  match l with
  | [] => ret (Next b)
  | x :: l => let* r := f b x in match r with Next b => loopM f b l | Done _ => ret r end
  end.
Fixpoint repeat_ {B C} (n : nat) (f : B -> M (Step B C)) (b : B) : M C :=
  match n with
  | 0 => out_of_gas
  | S n => let* r := f b in match r with Next b => repeat_ n f b | Done c => ret c end
  end.
Definition repeatM {B C} (f : B -> M (Step B C)) (b : B) : M C := gassed (fun n => repeat_ n f b).

(** ** Access to the state *)

Definition newUid : M nat := fun s => Ok (s_uid s) (upd_s_uid S s).
Definition modSt (f : Statics -> Statics) : M unit := modify (upd_s_st f).
Definition getSt : M Statics := gets s_st.
Definition modRec (f : Recorder -> Recorder) : M unit := modify (upd_s_rec f).
Definition recording : M bool := gets (fun s => c_on (s_rec s)).
Definition getBI : M Builtin := gets s_builtin.

Definition getAttr (o : Op) : M OpAttr := gets (fun s => arr_getd (s_attrs s) (o_uid o)).
Definition modAttr (o : Op) (f : OpAttr -> OpAttr) : M unit :=
  modify (upd_s_attrs (fun a => arr_modify a (o_uid o) f)).
Definition allocAttr (a : OpAttr) : M nat :=
  fun s => Ok (arr_size (s_attrs s)) (upd_s_attrs (fun l => arr_push l a) s).

Definition getMod (m : ModId) : M ModData := gets (fun s => arr_getd (s_mods s) m).
Definition modMod (m : ModId) (f : ModData -> ModData) : M unit :=
  modify (upd_s_mods (fun a => arr_modify a m f)).
Definition allocMod (d : ModData) : M ModId :=
  fun s => Ok (arr_size (s_mods s)) (upd_s_mods (fun l => arr_push l d) s).
Definition cloneMod (m : ModId) : M ModId := let* d := getMod m in allocMod (set_m_mask [] d).
Definition modName (m : ModId) : M MName := fmap m_name (getMod m).

Definition getView (v : ViewId) : M ViewData := gets (fun s => arr_getd (s_views s) v).
Definition modView (v : ViewId) (f : ViewData -> ViewData) : M unit :=
  modify (upd_s_views (fun a => arr_modify a v f)).
Definition allocView (d : ViewData) : M ViewId :=
  fun s => Ok (arr_size (s_views s)) (upd_s_views (fun l => arr_push l d) s).

Definition getT (t : TermId) : M TermData := gets (fun s => arr_getd (s_terms s) t).
Definition modT (t : TermId) (f : TermData -> TermData) : M unit :=
  modify (upd_s_terms (fun a => arr_modify a t f)).
Definition allocT (d : TermData) : M TermId :=
  fun s => Ok (arr_size (s_terms s)) (upd_s_terms (fun l => arr_push l d) s).
Definition getSubs (i : nat) : M (list TermId) := gets (fun s => arr_getd (s_subs s) i).
Definition subsOf (d : TermData) : M (list TermId) := getSubs (t_subs d).
Definition kids (t : TermId) : M (list TermId) := let* d := getT t in subsOf d.
Definition newSubs (a : list TermId) : M nat :=
  if is_nil a then ret 0
  else fun s => Ok (arr_size (s_subs s)) (upd_s_subs (fun l => arr_push l a) s).
Definition setKid (t : TermId) (i : nat) (k : TermId) : M unit :=
  let* d := getT t in
  modify (upd_s_subs (fun a => arr_modify a (t_subs d) (set_nth i k))).

Definition getPool (i : nat) : M (list Op) := gets (fun s => arr_getd (s_pools s) i).

(** Output is collected, and printed after each command; the browser version
    takes it from here. *)
Definition put (x : string) : M unit := modify (upd_s_out (cons x)).
Definition putLn (x : string) : M unit := put x ;; put nl.
Definition flush : M unit :=
  modify (fun s =>
    if is_nil (s_out s) || c_on (s_rec s) then s else
    set_s_out [] (set_s_flushes (h_emit (s_host s) (s_flushes s) (cat (rev (s_out s)))) s)).

Definition now : M Z :=
  fun s => Ok (h_clock (s_host s) (s_ticks s)) (upd_s_ticks S s).
Definition getS : M Session := gets s_sess.
Definition modS (f : Session -> Session) : M unit := modify (upd_s_sess f).
Definition getSrc : M Src := gets s_src.
Definition modSrc (f : Src -> Src) : M unit := modify (upd_s_src f).
(** Run with another source of commands. *)
Definition withSrc {A} (r : Src) (x : M A) : M A := fun s =>
  match x (set_s_src r s) with
  | Ok a s' => Ok a (set_s_src (s_src s) s')
  | Fail e s' => Fail e (set_s_src (s_src s) s')
  end.
(** Run with another source and a session of its own. *)
Definition isolated {A} (r : Src) (n : Session) (x : M A) : M A := fun s =>
  match x (set_s_src r (set_s_sess n s)) with
  | Ok a s' => Ok a (set_s_src (s_src s) (set_s_sess (s_sess s) s'))
  | Fail e s' => Fail e (set_s_src (s_src s) (set_s_sess (s_sess s) s'))
  end.

Definition eqn_eqb_uid (a b : Equation) : bool := (e_uid a =? e_uid b) && negb (e_uid a =? 0).
