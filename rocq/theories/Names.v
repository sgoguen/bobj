(** Names of modules, sorts, the subsort relation, operations.

    Terms know their parent, operations receive attributes after they were
    used in terms, and modules carry the view that describes them: BOBJ relies
    on shared mutable objects.  Those live in arrays (see [State.v]) and are
    named by a number.  Values that never change (names, sorts) are plain data
    with a [key] that is used for equality. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition sysDefault : string := "system-default".
Definition sysIntro : string := "system-introduced".
Definition sysRetract : string := "system-retract".

(** * Module names *)

(** What a renaming changes: key and new key, name and new name. *)
Definition renaming := list ((string * string) * (string * string)).

(** A module expression in evaluated form.  The option is the view that led
    to this name, see [instanceBy1]. *)
Inductive MNode :=
| Atom (s : string) (subs : list MName)
| Annot (s : string) (m : MName)
| Sum (a b : MName)
| Ren (m : MName) (map : renaming)
| Inst (m : MName) (args : list MArg)
with MName :=
| MkName (key : string) (node : MNode) (view : option MArg)
(** An argument of an instance: a module, or a view with its number and the
    names of its two modules. *)
with MArg :=
| AMod (m : MName)
| AView (name : string) (id : nat) (src tgt : MName).

Definition nm_key (m : MName) : string := match m with MkName k _ _ => k end.
Definition nm_node (m : MName) : MNode := match m with MkName _ n _ => n end.
Definition nm_view (m : MName) : option MArg := match m with MkName _ _ v => v end.
Definition with_view (m : MName) (v : MArg) : MName := MkName (nm_key m) (nm_node m) (Some v).
Definition nm_eqb (a b : MName) : bool := String.eqb (nm_key a) (nm_key b).

Definition ren_str (m : renaming) : string :=
  join ", " (map (fun '(_, (a, b)) => "sort " ^^ a ^^ " to " ^^ b) m).

Fixpoint nm_str (m : MName) : string :=
  match m with MkName _ nd _ => node_str nd end
with node_str (nd : MNode) : string :=
  match nd with
  | Atom s _ => s
  | Annot s m => "(" ^^ s ^^ ":" ^^ nm_str m ^^ ")"
  | Sum a b => nm_str a ^^ " + " ^^ nm_str b
  | Ren m r => "(" ^^ nm_str m ^^ ") * (" ^^ ren_str r ^^ ")"
  | Inst m l => nm_str m ^^ "[" ^^ join ", " (map arg_str l) ^^ "]"
  end
with arg_str (a : MArg) : string :=
  match a with AMod m => nm_str m | AView n _ _ _ => n end.

Definition atom_of (s : string) (subs : list MName) : MName := MkName s (Atom s subs) None.
Definition atom (s : string) : MName := atom_of s [].
#[global] Instance inh_name : Inh MName := atom "".
Definition annot' (s : string) (m : MName) : MName :=
  MkName ("(" ^^ s ^^ ":" ^^ nm_key m ^^ ")") (Annot s m) None.
Definition nm_sum (a b : MName) : MName :=
  MkName ("<" ^^ nm_key a ^^ "+" ^^ nm_key b ^^ ">") (Sum a b) None.
Definition nm_inst (m : MName) (l : list MArg) : MName :=
  MkName (nm_key m ^^ "[" ^^ join "," (map arg_str l) ^^ "]") (Inst m l) None.
Definition nm_ren (m : MName) (r : renaming) : MName :=
  let ks := isort str_ltb (map (fun '((a, b), _) => a ^^ "=>" ^^ b) r) in
  MkName (nm_key m ^^ "*(" ^^ join ";" ks ^^ ")") (Ren m r) None.

Definition is_atom (m : MName) : bool := match nm_node m with Atom _ _ => true | _ => false end.
(** Java's [hasNotation()]. *)
Definition is_annot (m : MName) : bool := match nm_node m with Annot _ _ => true | _ => false end.
(** The Java field [atom], null except for atoms and annotations. *)
Definition atom_str (m : MName) : option string :=
  match nm_node m with Atom s _ | Annot s _ => Some s | _ => None end.
Definition is_atom_of (m : MName) (s : string) : bool :=
  match atom_str m with Some x => String.eqb x s | None => false end.
(** The Java field [subexps], as far as it holds module names. *)
Definition nm_subs (m : MName) : list MName :=
  match nm_node m with
  | Atom _ l => l | Annot _ m => [m] | Sum a b => [a; b] | Ren m _ => [m] | Inst m _ => [m]
  end.

Definition annotate (m : MName) (s : string) : MName :=
  match nm_node m with
  | Inst b _ => if is_annot b && is_atom_of b s then m else annot' s m
  | _ => annot' s m
  end.

Fixpoint has_notation (s : string) (m : MName) : bool :=
  match m with
  | MkName _ (Annot a _) _ => String.eqb a s
  | MkName _ (Inst b l) _ =>
      is_atom_of b s ||
      existsb (fun a => match a with
                        | AMod x => has_notation s x
                        | AView n _ _ t => String.eqb n (nm_str t)
                        end) l
  | _ => false
  end.

Definition ch_abs (m old new : MName) : MName := if nm_eqb m old then new else m.

(** Replace the name [old] everywhere. *)
Fixpoint ch (old new m : MName) : MName :=
  if nm_eqb m old then new else
  match m with
  | MkName _ nd _ =>
      match nd with
      | Atom _ _ => m
      | Annot s b => annotate (ch old new b) s
      | Sum a b => nm_sum (ch old new a) (ch old new b)
      | Ren b r => nm_ren (ch old new b) r
      | Inst b l =>
          nm_inst (ch old new b)
            (map (fun a =>
               match a with
               | AMod x => AMod (ch old new x)
               | AView n i s t =>
                   if String.eqb (nm_str t) n then
                     let other := AView (nm_str (ch old new t)) i s t in
                     match nm_view new with
                     | Some (AView _ _ vs _ as v) => if nm_eqb vs t then v else other
                     | _ => other
                     end
                   else a
               end) l)
      end
  end.

(** Rename a parameter. *)
Fixpoint ch_param (old new : string) (m : MName) : MName :=
  match m with
  | MkName _ nd _ =>
      match nd with
      | Atom _ _ => m
      | Annot s b => if String.eqb s old then annotate b new else annotate (ch_param old new b) s
      | Sum a b => nm_sum (ch_param old new a) (ch_param old new b)
      | Ren b r => nm_ren (ch_param old new b) r
      | Inst b l =>
          nm_inst (ch_param old new b)
            (map (fun a => match a with AMod x => AMod (ch_param old new x) | _ => a end) l)
      end
  end.

Fixpoint contains_token (s : string) (m : MName) : bool :=
  match m with
  | MkName _ nd _ =>
      match nd with
      | Atom a _ | Annot a _ => String.eqb a s
      | Sum a b => contains_token s a || contains_token s b
      | Inst b _ => contains_token s b
      | Ren _ _ => false
      end
  end.

(** * Sorts *)

Inductive SKind := Plain | Initial | Hidden.

Record Srt := mkSrt {
  s_name : string;
  s_mod : MName;
  s_kind : SKind;
  s_info : string;
  s_key : string
}.

Definition srt_eqb (a b : Srt) : bool := String.eqb (s_key a) (s_key b).
Definition noInfo : string := "no information available.".
Definition mk_sort (name : string) (md : MName) (k : SKind) (info : string) : Srt :=
  mkSrt name md k info (name ^^ "." ^^ nm_key md).
Definition sort_in (name : string) (md : MName) : Srt := mk_sort name md Plain noInfo.
#[global] Instance inh_srt : Inh Srt := sort_in "" inh.
Definition s_sys (s : Srt) : bool := String.eqb (s_info s) sysDefault.
Definition is_hidden (s : Srt) : bool := match s_kind s with Hidden => true | _ => false end.
Definition is_initial (s : Srt) : bool := match s_kind s with Initial => true | _ => false end.

(** The kinds of the modules whose names must not be annotated. *)
Definition Env := list (MName * nat).
Definition env_initial (e : Env) (m : MName) : bool :=
  match find (fun p => nm_eqb (fst p) m) e with Some (_, t) => t =? 0 | None => false end.

Definition s_annotate (n : string) (env : Env) (s : Srt) : Srt :=
  if s_sys s || env_initial env (s_mod s) || is_annot (s_mod s) || is_initial s then s
  else mk_sort (s_name s) (annotate (s_mod s) n) Plain (s_info s).
Definition s_map_mod (f : MName -> MName) (s : Srt) : Srt :=
  mk_sort (s_name s) (f (s_mod s)) (s_kind s) (s_info s).
Definition s_ch (a b : MName) : Srt -> Srt := s_map_mod (ch a b).
Definition s_ch_abs (a b : MName) : Srt -> Srt := s_map_mod (fun m => ch_abs m a b).
Definition s_ch_param (a b : string) : Srt -> Srt := s_map_mod (ch_param a b).

(** * The subsort relation, kept transitively closed

    Each sort with the sorts below it. *)

Definition SubS := list (Srt * list Srt).

Definition sub_kids (r : SubS) (p : Srt) : option (list Srt) := lookupP srt_eqb r p.
Definition sub_put (r : SubS) (p : Srt) (v : list Srt) : SubS := putP srt_eqb r p v.
Definition s_ins (v : list Srt) (s : Srt) : list Srt := addnew srt_eqb s v.

(** [None]: the pair contradicts the relation. *)
Definition sub_add (r : SubS) (parent child : Srt) : option SubS :=
  let pv := odflt [] (sub_kids r parent) in
  let cv := if srt_eqb parent child then [] else odflt [] (sub_kids r child) in
  if memb srt_eqb parent cv then None else
  let pv := fold_left s_ins cv (s_ins pv child) in
  let r := sub_put (sub_put r parent pv) child cv in
  Some (map (fun '(k, v) =>
    if memb srt_eqb parent v then (k, fold_left s_ins cv (s_ins v child)) else (k, v)) r).

Definition is_sub_of (r : SubS) (parent child : Srt) : bool :=
  (String.eqb (s_name parent) "Universal" && s_sys parent) ||
  match sub_kids r parent with Some v => memb srt_eqb child v | None => false end.

(** A sort below [s2] that also fits [s1]. *)
Definition sub_can_apply (r : SubS) (s1 s2 : Srt) : option Srt :=
  match sub_kids r s2 with Some v => find (is_sub_of r s1) v | None => None end.

Definition sub_map (r : SubS) (f : Srt -> Srt) : SubS :=
  fold_left (fun acc '(k, v) => sub_put acc (f k) (map f v)) r [].

(** Like [sub_map], but rebuilt pair by pair, ignoring contradictions. *)
Definition sub_map_add (r : SubS) (f : Srt -> Srt) : SubS :=
  fold_left (fun acc '(k, v) =>
    fold_left (fun acc c => odflt acc (sub_add acc (f k) (f c))) v acc) r [].

(** * Variables and operations *)

Record Var := mkVar { w_uid : nat; w_name : string; w_sort : Srt }.
#[global] Instance inh_var : Inh Var := mkVar 0 "" inh.
Definition var_eqb (a b : Var) : bool :=
  String.eqb (w_name a) (w_name b) && srt_eqb (w_sort a) (w_sort b).

Inductive Tok := TStr (s : string) | TSort (s : Srt).
#[global] Instance inh_tok : Inh Tok := TStr "".

(** The part of an operation that never changes; [o_uid] finds the rest. *)
Record Op := mkOp {
  o_uid : nat;
  o_name : string;
  o_pieces : list string;  (** text between the argument positions, trimmed *)
  o_modo : option MName;
  o_args : list Srt;
  o_res : Srt;
  o_prod : list Tok;
  o_key : string
}.
#[global] Instance inh_op : Inh Op := mkOp 0 "" [] None [] inh [] "".

Definition op_eqb (a b : Op) : bool := String.eqb (o_key a) (o_key b).
Definition o_mod (o : Op) : MName := odflt inh (o_modo o).
Definition arity (o : Op) : nat := length (o_args o).
Definition o_const (o : Op) : bool := is_nil (o_args o).
Definition is_mix (o : Op) : bool := 1 <? length (o_pieces o).
Definition starts_hole (o : Op) : bool := starts "_" (o_name o).
Definition ends_hole (o : Op) : bool := ends "_" (o_name o).
Definition clean_name (o : Op) : string :=
  let r := if starts_hole o then trim (sdrop 1 (o_name o)) else o_name o in
  let r := if ends "_" r then trim (drop_right 1 r) else r in
  if shas r "_" then o_name o else r.

(** One blank around argument positions, as in [_ + _]. *)
Definition normalize_op (name : string) : string :=
  let parts := split_char "_" name in
  let n := length parts in
  trim (fold_left (fun r '(i, p) =>
    let p := trim p in
    let r := if ends "_" r then r ^^ " " ^^ p else r ^^ p in
    if S i <? n then
      if negb (ends "_" r) && negb (ends " " r) then r ^^ " _" else r ^^ "_"
    else r) (zipi parts) "").

Definition op_key (name : string) (args : list Srt) (res : Srt) (m : option MName) : string :=
  cat [name; ":"; cat (map (fun x => " " ^^ s_key x) args); "->"; s_key res;
       match m with Some m => "@" ^^ nm_key m | None => "" end].

Definition op_balanced (o : Op) : bool :=
  let opening s := smem s ["("; "{"; "["] in
  let closing s := smem s [")"; "}"; "]"] in
  let fix go l (st : list string) :=
    match l with
    | [] => is_nil st
    | TStr s :: l =>
        if opening s then go l (s :: st)
        else if closing s then
          match st with
          | [] => false
          | a :: r => if smem (a ^^ s) ["()"; "[]"; "{}"] then go l r else false
          end
        else go l st
    | TSort _ :: l => go l st
    end in
  go (o_prod o) [].

(** * Fixed names *)

Definition mTV : MName := atom "TRUTH-VALUE".
Definition mTruth : MName := atom "TRUTH".
Definition mBool : MName := atom "BOOL".
Definition mBOBJ : MName := atom "BOBJ".
Definition sys_sort (n m : string) : Srt := mk_sort n (atom m) Plain sysDefault.
Definition boolSort : Srt := sys_sort "Bool" "TRUTH-VALUE".
Definition univSort : Srt := sys_sort "Universal" "TRUTH".
Definition idSort : Srt := sys_sort "Id" "QID".
Definition keyTrue : string := op_key "true" [] boolSort (Some mTV).
Definition keyFalse : string := op_key "false" [] boolSort (Some mTV).
Definition keyMetaEq : string := op_key "_ == _" [univSort; univSort] boolSort (Some mTruth).
Definition keyMetaNeq : string := op_key "_ =/= _" [univSort; univSort] boolSort (Some mTruth).
Definition keyMetaIf : string :=
  op_key "if _ then _ else _ fi" [boolSort; univSort; univSort] univSort (Some mTruth).
Definition keyAnd : string := op_key "_ and _" [boolSort; boolSort] boolSort (Some mBool).
Definition keyOr : string := op_key "_ or _" [boolSort; boolSort] boolSort (Some mBool).
Definition keyNot : string := op_key "not _" [boolSort] boolSort (Some mBool).
Definition keyIdEq : string := op_key "_ === _" [univSort; univSort] boolSort (Some (atom "IDENTICAL")).
Definition keyIdNeq : string := op_key "_ =/== _" [univSort; univSort] boolSort (Some (atom "IDENTICAL")).
Definition keySetsort : string := op_key "~setsort~" [univSort; univSort] univSort (Some mBOBJ).
Definition keySort : string := op_key "~sort~" [univSort] idSort (Some mBOBJ).
Definition keyFinalSort : string := op_key "~sort*~" [univSort] idSort (Some mBOBJ).
Definition is_key (o : Op) (k : string) : bool := String.eqb (o_key o) k.
