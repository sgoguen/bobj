(** Operations and signatures: sorts, subsorts, operations and tokens of a
    module. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util Names State.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition plural_args (n : nat) (name : string) : string :=
  "Expect " ^^ show_nat n ^^ " argument(s) for operation " ^^ name.

Definition newVar (name : string) (so : Srt) : M Var :=
  let* u := newUid in ret (mkVar u (trim name) so).
Definition reSort (v : Var) (so : Srt) : M Var :=
  let* u := newUid in ret (mkVar u (w_name v) so).

(** * Making operations *)

Definition op_prod (name : string) (args : list Srt) : list Tok :=
  let words x := map TStr (tokenize_by (ceqb " ") x) in
  let parts := split_char "_" name in
  if is_nil args then words name
  else if 1 <? length parts then
    flat_map (fun '(i, p) => words p ++ match nth_error args i with Some a => [TSort a] | None => [] end)
      (zipi parts)
  else
    let fix go l := match l with
                    | [] => [] | [a] => [TSort a] | a :: l => TSort a :: TStr "," :: go l end in
    TStr name :: TStr "(" :: go args ++ [TStr ")"].

Definition newOp (name : string) (args : list Srt) (res : Srt) (m : option MName) : M Op :=
  if sempty (trim name) then fail ESig "Empty string can't be operation name" else
  let holes := length (split_char "_" name) in
  if (1 <? holes) && negb (holes - 1 =? length args) then
    fail ESig (plural_args (holes - 1) name) else
  let t := trim name in
  let prio :=
    if holes =? 1 then 0%Z
    else if negb (starts "_" t) && negb (ends "_" t) then 0%Z
    else if negb (starts "_" t) && ends "_" t && (length args =? 1) then 15%Z
    else 41%Z in
  let nm := normalize_op t in
  let* uid := allocAttr (set_a_prio prio inh) in
  ret (mkOp uid nm (map trim (split_char "_" nm)) m args res (op_prod name args)
         (op_key nm args res m)).

(** A new operation with the attributes of another one. *)
Definition deriveOp (o : Op) (name : string) (args : list Srt) (res : Srt) (m : option MName)
    (f : OpAttr -> OpAttr) : M Op :=
  let* n := newOp name args res m in
  let* a := getAttr o in
  modAttr n (fun _ => f a) ;;
  ret n.

Definition copyOp (o : Op) : M Op :=
  let* a := getAttr o in
  let* uid := allocAttr a in
  ret (mkOp uid (o_name o) (o_pieces o) (o_modo o) (o_args o) (o_res o) (o_prod o) (o_key o)).

Fixpoint mapNames_ (n : nat) (fs : Srt -> Srt) (fm : MName -> MName) (o : Op) : M Op :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* p := deriveOp o (o_name o) (map fs (o_args o)) (fs (o_res o))
                  (option_map fm (o_modo o)) id in
      let* a := getAttr o in
      let* i := omapM (mapNames_ n fs fm) (a_id a) in
      let* j := omapM (mapNames_ n fs fm) (a_implicitId a) in
      modAttr p (fun x => set_a_id i (set_a_implicitId j x)) ;;
      ret p
  end.
Definition mapNames (fs : Srt -> Srt) (fm : MName -> MName) (o : Op) : M Op :=
  gassed (fun n => mapNames_ n fs fm o).

Definition op_ch (a b : MName) : Op -> M Op := mapNames (s_ch a b) (ch a b).
Definition op_ch_abs (a b : MName) : Op -> M Op := mapNames (s_ch_abs a b) (fun m => ch_abs m a b).
Definition op_ch_param (a b : string) : Op -> M Op := mapNames (s_ch_param a b) (ch_param a b).
Definition op_ch_sort (a b : Srt) : Op -> M Op :=
  mapNames (fun s => if srt_eqb s a then b else s) id.

Definition op_annotate (n : string) (env : Env) (o : Op) : M Op :=
  let* a := getAttr o in
  if String.eqb (a_info a) sysDefault || env_initial env (o_mod o) || is_annot (o_mod o) then ret o
  else deriveOp o (o_name o) (map (s_annotate n env) (o_args o)) (s_annotate n env (o_res o))
         (Some (annotate (o_mod o) n)) (set_a_implicitId None).

(** Rename when the words of the name match those of [frm]. *)
Fixpoint renameOp_ (n : nat) (frm to : string) (o : Op) : M Op :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let ws := tokenize_by (fun c => ceqb c "_" || ceqb c " ") in
      if negb (list_eqb String.eqb (ws frm) (ws (o_name o))) then ret o else
      let* p := newOp to (o_args o) (o_res o) (o_modo o) in
      let* a := getAttr o in
      let* i := omapM (renameOp_ n frm to) (a_id a) in
      (* the priority is the default of the new name, and the information is dropped *)
      modAttr p (fun x => set_a_prio (a_prio x) (set_a_info (a_info x) (set_a_id i a))) ;;
      ret p
  end.
Definition renameOp (o : Op) (frm to : string) : M Op := gassed (fun n => renameOp_ n frm to o).

Definition setGather (g : list string) (o : Op) : M unit :=
  if negb (length g =? arity o) then
    fail ESig ("expect " ^^ show_nat (arity o) ^^ " in gather definition")
  else modAttr o (set_a_gather (Some g)).

Definition is_sys_op (o : Op) : M bool := let* a := getAttr o in ret (String.eqb (a_info a) sysDefault).
Definition is_attribute (o : Op) : M bool :=
  let* a := getAttr o in ret (negb (is_hidden (o_res o)) && a_behavioral a).
Definition is_method (o : Op) : M bool :=
  let* a := getAttr o in ret (is_hidden (o_res o) && a_behavioral a).
Definition identity (a : OpAttr) : option Op := or_else (a_id a) (a_implicitId a).
(** Is this one of the operations [r:S>T(_)]? *)
Definition is_retract (o : Op) : M bool :=
  if starts "r:" (o_name o) then let* a := getAttr o in ret (String.eqb (a_info a) sysRetract)
  else ret false.

Definition newSysOp (name : string) (args : list Srt) (res : Srt) (m : MName) : M Op :=
  let* o := newOp name args res (Some m) in
  modAttr o (set_a_info sysDefault) ;;
  ret o.
Definition setsortOp : M Op := newSysOp "~setsort~" [univSort; univSort] univSort mBOBJ.
Definition sortOp : M Op := newSysOp "~sort~" [univSort] idSort mBOBJ.
Definition finalSortOp : M Op := newSysOp "~sort*~" [univSort] idSort mBOBJ.
Definition trueOp : M Op := newSysOp "true" [] boolSort mTV.
Definition falseOp : M Op := newSysOp "false" [] boolSort mTV.

(** * Questions about a signature *)

Definition same_form (o op : Op) : bool :=
  if length (o_prod o) =? length (o_prod op) then
    forallb (fun '(x, y) =>
      match x, y with
      | TStr a, TStr b => String.eqb (trim a) (trim b)
      | TSort _, TSort _ => true
      | _, _ => false
      end) (combine (o_prod o) (o_prod op))
  else if (arity op =? 1) && (arity o =? 1) then
    String.eqb (o_name o) (o_name op ^^ " _") || starts (o_name o ^^ " _") (o_name op)
  else false.

(** [op] is an overloaded version of [o] with larger sorts. *)
Definition lessS (subs : SubS) (o op : Op) : bool :=
  if negb (same_form o op) || negb (arity o =? arity op) then false else
  let less a b := is_sub_of subs b a in
  if arity o =? 0 then less (o_res o) (o_res op) else
  let ps := combine (o_args o) (o_args op) in
  if forallb (fun '(a, b) => srt_eqb a b || less a b) ps then
    if existsb (fun '(a, b) => less a b) ps
    then srt_eqb (o_res o) (o_res op) || less (o_res o) (o_res op)
    else less (o_res o) (o_res op)
  else false.

Section Sig.
  Variable s : ModData.

  Definition has_sort (x : Srt) : bool := memb srt_eqb x (m_sorts s).
  Definition has_sys_sort (x : Srt) : bool := existsb (fun y => srt_eqb y x && s_sys y) (m_sorts s).
  Definition sys_sort_named (n m : string) : bool := has_sys_sort (sort_in n (atom m)).
  Definition has_op (o : Op) : bool := memb op_eqb o (m_ops s).
  Definition vars_on (x : Srt) : list Var := filter (fun v => srt_eqb (w_sort v) x) (m_vars s).
  Definition less_sort (child parent : Srt) : bool := is_sub_of (m_subs s) parent child.
  Definition is_sub (child parent : Srt) : bool := srt_eqb child parent || less_sort child parent.
  Definition can_apply (a b : Srt) : option Srt := sub_can_apply (m_subs s) a b.
  Definition op_less (a b : Op) : bool := lessS (m_subs s) a b.

  Definition ops_by (args : list Srt) (res : Srt) : list Op :=
    filter (fun o => (arity o =? length args) && is_sub (o_res o) res
                     && list_eqb srt_eqb (o_args o) args) (m_ops s).

  (** Does [nm] spell the operation [o], with [_] for the arguments? *)
  Definition spells (o : Op) (nm : string) : bool :=
    let fix go (l : list Tok) (n : string) : bool :=
      match l with
      | [] => sempty (trim n)
      | TSort _ :: l =>
          if starts "_" n then go l (trim (sdrop 1 n))
          else if sempty n && is_nil l then true
          else false
      | TStr p :: l =>
          if starts (p ^^ " ") n || starts (p ^^ "_") n then go l (trim (sdrop (blen p) n))
          else if (length l =? 1) && String.eqb n p then go l ""
          else false
      end in
    go (o_prod o) nm.

  Definition ops_named (nm : string) : list Op :=
    filter (fun o => String.eqb (o_name o) nm || spells o nm) (m_ops s).
  Definition consts_named (nm : string) : list Op :=
    filter (fun o => o_const o && String.eqb (o_name o) nm) (m_ops s).
  Definition clean_named (nm : string) : list Op :=
    filter (fun o => String.eqb (clean_name o) nm) (m_ops s).
  Definition has_operation (nm : string) (args : list Srt) (res : Srt) : bool :=
    let nm := normalize_op nm in
    existsb (fun o => String.eqb (o_name o) nm && srt_eqb (o_res o) res
                      && list_eqb srt_eqb (o_args o) args) (m_ops s).

  Definition super_sort (a b : Srt) : option Srt :=
    fold_left (fun r t =>
      if is_sub a t && is_sub b t then
        match r with Some x => if is_sub t x then Some t else r | None => Some t end
      else r) (m_sorts s) None.
  Definition common_sub (a b : Srt) : bool := existsb (fun t => is_sub t a && is_sub t b) (m_sorts s).
  Definition common_super (a b : Srt) : bool :=
    existsb (fun t => negb (srt_eqb t univSort) && is_sub a t && is_sub b t) (m_sorts s).

  Definition sort_named (n : string) : list Srt := filter (fun x => String.eqb (s_name x) n) (m_sorts s).
  Definition sort_str (x : Srt) : string :=
    if length (sort_named (s_name x)) =? 1 then s_name x
    else s_name x ^^ "." ^^ nm_str (s_mod x).

  Definition principal : Srt :=
    let f := (m_sorts s)!!0 in
    if srt_eqb f boolSort && s_sys f && (2 <? length (m_sorts s)) then (m_sorts s)!!2 else f.

  Definition direct_supers (x : Srt) : list Srt :=
    fold_left (fun l t =>
      if negb (srt_eqb t univSort) && negb (srt_eqb t x) && is_sub x t then
        let b := filter (fun y => is_sub y t) l in if is_nil b then [t] else b
      else l) (m_sorts s) [].
  Definition direct_subs (x : Srt) : list Srt :=
    fold_left (fun l t =>
      let b := filter (fun y => negb (is_sub y t) && is_sub t y) l in if is_nil b then [t] else b)
      (odflt [] (sub_kids (m_subs s) x)) [].

  Definition has_token (t : string) : bool := String.eqb t "=" || smem t (m_tokens s).

  (** Split a run of characters into tokens of the signature. *)
  Fixpoint decompose_ (n : nat) (st : string) : option string :=
    match n with
    | 0 => None
    | S n =>
        if sempty (trim st) then Some ""
        else if starts "(" st || starts ")" st || starts "," st then
          if 1 <? blen st
          then option_map (fun t => stake 1 st ^^ " " ^^ t) (decompose_ n (sdrop 1 st))
          else Some st
        else
          let r :=
            match find (fun t => starts t st) (m_tokens s) with
            | Some t => option_map (fun r => t ^^ " " ^^ r) (decompose_ n (sdrop (blen t) st))
            | None =>
                match parse_int st with
                | Some k =>
                    if ((0 <=? k)%Z && sys_sort_named "Nat" "NAT")
                       || ((k <? 0)%Z && sys_sort_named "Int" "INT") then Some (st ^^ " ") else None
                | None => None
                end
            end in
          match r with
          | Some _ => r
          | None =>
              if starts "." st then
                let u := sdrop 1 st in Some (". " ^^ odflt u (decompose_ n u))
              else None
          end
    end.
  Definition decompose (st : string) : option string := decompose_ (S (blen st)) st.

  Definition opStr (o : Op) : M string :=
    let* a := getAttr o in
    let r := cat (["op "; o_name o; " :"] ++ map (fun x => " " ^^ sort_str x) (o_args o)
                  ++ [" -> "; sort_str (o_res o); " "]) in
    let flag (b : bool) x := if b then x else "" in
    let t := cat [
      flag (a_assoc a) "assoc "; flag (a_comm a) "comm "; flag (a_idem a) "idem ";
      match a_id a with Some i => "idr: " ^^ o_name i ^^ " " | None => "" end;
      flag (negb (a_behavioral a)) "ncong ";
      flag (negb (a_prio a =? 0)%Z && negb (a_prio a =? 2147483647)%Z) ("prec " ^^ show_Z (a_prio a) ^^ " ");
      match a_gather a with Some g => "gather(" ^^ join ", " g ^^ ") " | None => "" end;
      match a_strategy a with Some g => "strat (" ^^ join ", " (map show_Z g) ^^ ") " | None => "" end] in
    ret (if sempty t then r else r ^^ "[" ^^ drop_right 1 t ^^ "] ").

  Definition var_str (v : Var) : string := "var " ^^ w_name v ^^ " : " ^^ sort_str (w_sort v).
End Sig.

(** * Building signatures *)

(** Insert into the token list, which is sorted by decreasing length. *)
Definition add_tok (t : string) (s : ModData) : ModData :=
  if smem t (m_tokens s) then s else
  match find_index (fun u => slen u <? slen t) (m_tokens s) with
  | Some i => upd_m_tokens (insert_nth i t) s
  | None => upd_m_tokens (fun l => l ++ [t]) s
  end.
Definition add_mod_tokens (m : MName) (s : ModData) : ModData :=
  match nm_node m with Atom a _ => add_tok a s | _ => s end.

Definition addSort (m : ModId) (x : Srt) : M unit := modMod m (fun s =>
  if has_sort s x then s
  else if (1 <? m_params s) && (m_params s =? length (m_sorts s)) then
    upd_m_sorts (insert_nth 2 x) s
  else upd_m_sorts (fun l => l ++ [x]) s).

Definition addVar (m : ModId) (v : Var) : M unit :=
  let* s := getMod m in
  if negb (has_sort s (w_sort v)) then
    fail ESig (cat ["Variable "; w_name v; " has an unknown sort: "; s_name (w_sort v)])
  else modMod m (fun s =>
    let add l := l ++ [w_name v] in
    upd_m_firsts add (upd_m_lasts add (add_tok (w_name v) (upd_m_vars (fun l => l ++ [v]) s)))).

Definition sort_text (x : Srt) : string := "sort " ^^ s_name x ^^ "." ^^ nm_str (s_mod x).

Definition addSubsort (m : ModId) (parent child : Srt) : M unit :=
  let* s := getMod m in
  if negb (has_sort s parent) then fail ESig ("Unknown sort: " ^^ s_name parent)
  else if negb (has_sort s child) then fail ESig ("Unknown sort: " ^^ s_name child)
  else match sub_add (m_subs s) parent child with
       | Some r => modMod m (set_m_subs r)
       | None => fail ESig (cat ["contradiction subsort: "; s_name parent; " and "; s_name parent])
       end.
Definition addSubsorts (m : ModId) (r : SubS) : M unit :=
  iterM (fun '(p, v) => iterM (addSubsort m p) v) r.

(** ** Attributes of operations *)

Definition binArgs (o : Op) : M (Srt * Srt) :=
  match o_args o with
  | [a; b] => ret (a, b)
  | _ => fail ESig ("Expect two arguments for " ^^ o_name o)
  end.
Definition set_if (o : Op) (ok : bool) (f : OpAttr -> OpAttr) (what : string) : M unit :=
  if ok then modAttr o f else fail ESig ("Inconsistent argument sorts for " ^^ what).

Definition setAssoc (o : Op) : M unit :=
  let* (a, b) := binArgs o in
  set_if o (srt_eqb a (o_res o) && srt_eqb b (o_res o)) (set_a_assoc true) "associativity".
Definition setAssocS (s : ModData) (o : Op) : M unit :=
  let* (a, b) := binArgs o in
  let ok x := is_sub s (o_res o) x || is_sub s x (o_res o) || common_sub s (o_res o) x in
  set_if o (ok a && ok b) (set_a_assoc true) "associativity".
Definition setComm (o : Op) : M unit :=
  let* (a, b) := binArgs o in
  set_if o (srt_eqb a b) (set_a_comm true) "communtativity".
Definition setCommS (s : ModData) (o : Op) : M unit :=
  let* (a, b) := binArgs o in
  set_if o (is_some (super_sort s a b)) (set_a_comm true) "communtativity".
Definition setIdem (o : Op) : M unit :=
  let* (a, b) := binArgs o in
  set_if o (srt_eqb a b) (set_a_idem true) "idempotence".
Definition setIdentity (s : ModData) (o i : Op) : M unit :=
  let* (a, b) := binArgs o in
  set_if o ((is_sub s (o_res i) a || is_sub s (o_res i) b) && o_const i) (set_a_id (Some i)) "identity".

(** ** Adding an operation *)

(** The overloaded operations related to [o], smallest first. *)
Definition compatOps (s : ModData) (o : Op) : M (list Op) :=
  match sm_get (o_key o) (m_compat s) with Some i => getPool i | None => ret [o] end.

(** The rest of the pool after [o], with the original's way of dropping entries. *)
Definition greaterCompat (s : ModData) (o : Op) : M (list Op) :=
  match sm_get (o_key o) (m_compat s) with
  | None => ret []
  | Some i =>
      let fix go (n i : nat) (p : list Op) : list Op :=
        match n with
        | 0 => p
        | S n =>
            match nth_error p i with
            | None => p
            | Some t => if op_eqb t o then tl p else go n (S i) (tl p)
            end
        end in
      let* p := getPool i in ret (go (S (length p)) 0 p)
  end.

Definition push_word (t : Tok) (a : list string) : list string :=
  match t with TStr x => addnew String.eqb (trim x) a | TSort _ => a end.

Definition addOp (m : ModId) (o : Op) : M unit :=
  let* s := getMod m in
  match find (fun a => negb (has_sort s a)) (o_args o ++ [o_res o]) with
  | Some a => fail ESig ("Unknown sort: " ^^ sort_text a)
  | None =>
      let finish := modMod m (fun s =>
        upd_m_firsts (push_word (hd inh (o_prod o)))
          (upd_m_lasts (push_word (lastd (o_prod o)))
             (upd_m_balanced (fun b => b && op_balanced o) s))) in
      if has_op s o then
        match find (fun x => op_eqb x o) (m_ops s) with
        | None => ret tt
        | Some old =>
            let* a := getAttr o in
            (if a_assoc a then modAttr old (set_a_assoc true)
             else if a_comm a then setComm old
             else when (a_idem a) (setIdem old)) ;;
            finish
        end
      else
        let* a := getAttr o in
        when ((arity o =? 2) && negb (a_assoc a))
          (let* r := findIdxM (fun x => if op_less s o x then fmap a_assoc (getAttr x) else ret false)
                       (ops_named s (o_name o)) in
           when (is_some r) (setAssocS s o)) ;;
        (* the pool of compatible operations *)
        let rel := find (fun t => negb (op_eqb t o) && (op_less s t o || op_less s o t)) (m_ops s) in
        let* pid :=
          match obind rel (fun t => sm_get (o_key t) (m_compat s)) with
          | Some i =>
              modify (upd_s_pools (fun ps => arr_modify ps i (fun p =>
                match find_index (op_less s o) p with
                | Some j => insert_nth j o p
                | None => p ++ [o]
                end))) ;; ret i
          | None => fun st => Ok (arr_size (s_pools st)) (upd_s_pools (fun l => arr_push l [o]) st)
          end in
        let* pool := getPool pid in
        modMod m (fun s => upd_m_ops (fun l => l ++ [o])
          (upd_m_compat (fun c => fold_left (fun c x => SM.add (o_key x) pid c) pool c) s)) ;;
        let* s := getMod m in
        let* a := getAttr o in
        let fits i x := is_sub s (o_res i) (o_args x)!!0 || is_sub s (o_res i) (o_args x)!!1 in
        when (arity o =? 2)
          (when (is_none (a_id a) && is_none (a_implicitId a))
             (let* l := greaterCompat s o in
              iterM (fun x =>
                let* b := getAttr x in
                match identity b with
                | Some i => when (fits i o) (modAttr o (set_a_implicitId (Some i)))
                | None => ret tt
                end) l) ;;
           match a_id a with
           | Some i =>
               iterM (fun t => when (op_less s t o)
                 (let* b := getAttr t in
                  when (is_none (a_id b) && is_none (a_implicitId b) && fits i t)
                    (modAttr t (set_a_implicitId (Some i))))) (m_ops s)
           | None => ret tt
           end) ;;
        modMod m (fun s =>
          fold_left (fun s t => add_tok t s) (tokenize_by (fun c => is_sp c || ceqb c "_") (o_name o)) s) ;;
        finish
  end.

Definition newMod (ty : nat) (name : MName) : M ModId :=
  allocMod (add_mod_tokens name (set_m_ty ty (set_m_name name inh))).
