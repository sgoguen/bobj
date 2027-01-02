(** Terms: construction, equality, printing, substitution.

    Functions named [f_] recurse on a bound; [f] calls them with the bound
    of the state. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util Names State Signature.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition tVar (v : Var) : M TermId :=
  allocT (set_t_head (HVar v) (set_t_retract [None] (set_t_sort (w_sort v) inh))).

(** A term over the list [sid] of subterms, which stays shared.  Without a
    signature the sorts of the arguments have to match exactly. *)
Definition mkShared (sig : option ModData) (o : Op) (sid : nat) : M TermId :=
  let* args := getSubs sid in
  if negb (arity o =? length args) then
    fail ETerm (cat [o_name o; " expects "; show_nat (arity o); " arguments."])
  else
    let* p := foldM (fun '(i, rets, hasR) '(a, want) =>
      let* d := getT a in
      let so := t_sort d in
      let bad := fail ETerm (cat ["The "; show_nat i; "-th arguments of "; o_name o;
                                  " should be "; s_name want; "."]) in
      let* r :=
        if srt_eqb so want then ret None else
        match sig with
        | None => bad
        | Some s =>
            if is_sub s so want then ret None
            else if is_sub s want so then ret (Some want)
            else match can_apply s want so with
                 | Some t => ret (Some t)
                 | None =>
                     if (length (direct_supers s want) =? 1) && (length (direct_supers s so) =? 1)
                     then ret (Some want) else bad
                 end
        end in
      ret (S i, r :: rets, hasR || t_hasRetract d)) (0, [], false) (combine args (o_args o)) in
    let '(_, rets, hasR) := p in
    let* isR := is_retract o in
    let* t := allocT (set_t_head (HOp o) (set_t_subs sid (set_t_retract (rev rets)
                (set_t_sort (o_res o) (set_t_hasRetract (hasR || isR) inh))))) in
    iterM (fun a => modT a (set_t_parent (Some t))) args ;;
    ret t.

Definition mkS (sig : option ModData) (o : Op) (args : list TermId) : M TermId :=
  let* sid := newSubs args in mkShared sig o sid.
Definition mkT (s : ModData) : Op -> list TermId -> M TermId := mkS (Some s).
(** Java's [new Term(op, args)]. *)
Definition mk0 : Op -> list TermId -> M TermId := mkS None.

Definition t_var (d : TermData) : option Var := match t_head d with HVar v => Some v | _ => None end.
Definition t_op (d : TermData) : option Op := match t_head d with HOp o => Some o | _ => None end.
Definition t_isVar (d : TermData) : bool := is_some (t_var d).
Definition t_isConst (d : TermData) : bool := match t_head d with HOp o => o_const o | _ => false end.
Definition t_isComposite (d : TermData) : bool :=
  match t_head d with HOp o => negb (o_const o) | _ => false end.
Definition head_retract (d : TermData) : bool := existsb is_some (t_retract d).
Definition isVarT (t : TermId) : M bool := fmap t_isVar (getT t).
Definition sortOf (t : TermId) : M Srt := fmap t_sort (getT t).

Definition topIs (t : TermId) (key : string) : M bool :=
  let* d := getT t in ret (match t_head d with HOp o => is_key o key | _ => false end).

Fixpoint copyT_ (n : nat) (sig : option ModData) (t : TermId) : M TermId :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar v => tVar v
      | HOp o => let* ks := subsOf d in let* ks := mapM (copyT_ n sig) ks in mkS sig o ks
      end
  end.
Definition copyT (sig : option ModData) (t : TermId) : M TermId := gassed (fun n => copyT_ n sig t).

Fixpoint needRetract_ (n : nat) (t : TermId) : M bool :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      if head_retract d then ret true else let* ks := subsOf d in anyM (needRetract_ n) ks
  end.
Definition needRetract (t : TermId) : M bool := gassed (fun n => needRetract_ n t).

(** * Associative arguments and equality *)

(** The arguments below operations that satisfy [p], last first. *)
Fixpoint flatten_ (n : nat) (p : Op -> bool) (t : TermId) (acc : list TermId) : M (list TermId) :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HOp o =>
          if p o then
            let* k := subsOf d in
            let* acc := flatten_ n p k!!0 acc in
            flatten_ n p k!!1 acc
          else ret (t :: acc)
      | _ => ret (t :: acc)
      end
  end.
Definition flatten (p : Op -> bool) (t : TermId) : M (list TermId) :=
  gassed (fun n => fmap (@rev _) (flatten_ n p t [])).
(** Java's [getAssocSubterms(op)]; [o] has to be associative. *)
Definition assocSubs (t : TermId) (o : Op) : M (list TermId) := flatten (fun p => op_eqb p o) t.
Definition assocSubsG (s : ModData) (t : TermId) (o : Op) : M (list TermId) :=
  flatten (fun p => op_eqb p o || ((arity p =? 2) && (op_less s p o || op_less s o p))) t.

(** Match the elements of two lists up to order, first fit. *)
Definition sameBag (eq : TermId -> TermId -> M bool) (a b : list TermId) : M bool :=
  let fix go (a b : list TermId) : M bool :=
    match a with
    | [] => ret true
    | x :: a =>
        let* r := findIdxM (eq x) b in
        match r with Some j => go a (erase_nth j b) | None => ret false end
    end in
  if length a =? length b then go a b else ret false.
Definition sameList (eq : TermId -> TermId -> M bool) (a b : list TermId) : M bool :=
  if length a =? length b then allM (fun '(x, y) => eq x y) (combine a b) else ret false.

(** Java's [Term.equals(Object)]: equality modulo associativity and
    commutativity. *)
Fixpoint eqT_ (n : nat) (a b : TermId) : M bool :=
  match n with
  | 0 => out_of_gas
  | S n =>
      if a =? b then ret true else
      let* da := getT a in
      let* db := getT b in
      match t_head da, t_head db with
      | HVar v, HVar w => ret (var_eqb v w)
      | HOp o, HOp p =>
          if negb (op_eqb o p) then ret false else
          let* at' := getAttr o in
          if a_assoc at' then
            let* x := assocSubs a o in
            let* y := assocSubs b p in
            if a_comm at' then sameBag (eqT_ n) x y else sameList (eqT_ n) x y
          else
            let* x := subsOf da in
            let* y := subsOf db in
            sameList (eqT_ n) x y
      | _, _ => ret false
      end
  end.
Definition eqT (a b : TermId) : M bool := gassed (fun n => eqT_ n a b).

(** A hidden term is compared modulo axioms only in behavioral contexts. *)
Definition allBehavioral (t : option TermId) : M bool :=
  repeatM (fun t =>
    match t with
    | None => ret (Done true)
    | Some t =>
        let* d := getT t in
        match t_head d with
        | HOp o => let* a := getAttr o in
                   ret (if a_behavioral a then Next (t_parent d) else Done false)
        | _ => ret (Done true)
        end
    end) t.

(** Java's [subst(var, term)] over the signature [sig], or over none. *)
Fixpoint substVar_ (n : nat) (sig : option ModData) (t : TermId) (v : Var) (r : TermId) : M TermId :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar w => if var_eqb w v then ret r else tVar w
      | HOp o =>
          let* ks := subsOf d in
          let* ks := mapM (fun k => substVar_ n sig k v r) ks in
          mkS sig o ks
      end
  end.
Definition substVar (sig : option ModData) (t : TermId) (v : Var) (r : TermId) : M TermId :=
  gassed (fun n => substVar_ n sig t v r).

(** Replace the maximal non-Boolean parts of a proposition by variables; [l]
    holds the parts. *)
Fixpoint extract_ (n : nat) (l : list TermId) (t : TermId) : M (TermId * list TermId) :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      let* k := subsOf d in
      let part :=
        let* r := findIdxM (eqT t) l in
        let '(i, l) := match r with Some i => (i, l) | None => (length l, l ++ [t]) end in
        let* v := newVar ("B" ^^ show_nat i) (sort_in "Bool" mTV) in
        let* x := tVar v in ret (x, l) in
      match t_head d with
      | HOp o =>
          if is_key o keyTrue || is_key o keyFalse then let* x := mk0 o [] in ret (x, l)
          else if is_key o keyAnd || is_key o keyOr then
            let* (a, l) := extract_ n l k!!0 in
            let* (b, l) := extract_ n l k!!1 in
            let* x := mk0 o [a; b] in ret (x, l)
          else if is_key o keyNot then
            let* (a, l) := extract_ n l k!!0 in
            let* x := mk0 o [a] in ret (x, l)
          else part
      | _ => part
      end
  end.

Section Equality.
  (** Reduce a term in a module; see [Engine.v]. *)
  Variable nf : ModId -> TermId -> M TermId.

  (** Truth tables: equality for all values of the variables [B0 ... B(n-1)]. *)
  Fixpoint boolEq (n : nat) (a b : TermId) : M bool :=
    match n with
    | 0 =>
        let* st := getSt in
        modSt (set_x_trace false) ;;
        let* bi := getBI in
        let* a := nf (b_bool bi) a in
        let* b := nf (b_bool bi) b in
        modSt (set_x_trace (x_trace st)) ;;
        eqT a b
    | S n =>
        let* v := newVar ("B" ^^ show_nat n) boolSort in
        let at' (mo : M Op) : M bool :=
          let* o := mo in
          let* c := mk0 o [] in
          let* x := substVar None a v c in
          let* y := substVar None b v c in
          boolEq n x y in
        andM (at' trueOp) (at' falseOp)
    end.

  (** Java's [equals(sig, term)]: also identifies overloaded operations, and
      propositions with the same truth table. *)
  Fixpoint eqS_ (n : nat) (s : ModData) (a b : TermId) : M bool :=
    match n with
    | 0 => out_of_gas
    | S n =>
        if a =? b then ret true else
        let* da := getT a in
        let* db := getT b in
        let* r :=
          match t_head da, t_head db with
          | HVar v, HVar w => ret (var_eqb v w)
          | HOp o, HOp p =>
              if op_eqb o p || op_less s o p || op_less s p o then
                let* x := subsOf da in
                let* y := subsOf db in
                let* at' := getAttr o in
                let* ok := if (a_assoc at' || a_comm at') && is_hidden (t_sort da)
                           then allBehavioral (t_parent da) else ret true in
                if a_assoc at' && ok then
                  let* pa := getAttr p in
                  if negb (a_assoc pa) then ret true else
                  let* x := assocSubsG s a o in
                  let* y := assocSubsG s b p in
                  if a_comm at' then sameBag (eqS_ n s) x y else sameList (eqS_ n s) x y
                else if a_comm at' && negb (a_assoc at') then
                  orM (andM (eqS_ n s x!!0 y!!0) (eqS_ n s x!!1 y!!1))
                      (if (ok : bool) then andM (eqS_ n s x!!0 y!!1) (eqS_ n s x!!1 y!!0) else ret false)
                else sameList (eqS_ n s) x y
              else ret false
          | _, _ => ret false
          end in
        if (r : bool) then ret true else
        let truth d := srt_eqb (t_sort d) boolSort && s_sys (t_sort d) in
        if truth da && truth db then
          (* only worthwhile when some connective is at the top of either side *)
          let conn d := match t_head d with
                        | HOp o => is_key o keyAnd || is_key o keyOr || is_key o keyNot
                        | _ => false
                        end in
          if negb (conn da || conn db) && negb (t_isConst da && t_isConst db) then
            (* both sides become variables: equal only if the terms are *)
            eqT a b
          else
            let* r := tryOpt (gassed (fun g =>
              let* (x, l) := extract_ g [] a in
              let* (y, l') := extract_ g l b in
              if length l =? length l' then
                let* same := andM (eqT x a) (eqT y b) in
                if (same : bool) then ret false else boolEq (length l) x y
              else ret false)) in
            ret (odflt false r)
        else ret false
    end.
  Definition eqS (s : ModData) (a b : TermId) : M bool := gassed (fun n => eqS_ n s a b).
End Equality.

Fixpoint isSubterm_ (n : nat) (a t : TermId) : M bool :=
  match n with
  | 0 => out_of_gas
  | S n => orM (eqT a t) (let* ks := kids t in anyM (isSubterm_ n a) ks)
  end.
Definition isSubterm (a t : TermId) : M bool := gassed (fun n => isSubterm_ n a t).

(** * Printing *)

Definition join_hole (r sub next : string) : string :=
  let r := trim_end r in
  let r := if ends "[" r || ends "(" r then r else r ^^ " " in
  let r := r ^^ sub in
  if starts "]" next || starts ")" next then r ^^ next else r ^^ " " ^^ next.
Definition parens (s : string) : string := "(" ^^ s ^^ ")".

(** Java's [toString()] and, with [full], [toFullString()], which shows
    retracts. *)
Fixpoint strT_ (n : nat) (full : bool) (t : TermId) : M string :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar v => ret (w_name v)
      | HOp o =>
          if o_const o then ret (o_name o) else
          let* ks := subsOf d in
          let arg (k : TermId) (rt : option Srt) : M string :=
            let* s := strT_ n full k in
            match rt with
            | Some x =>
                let* st := getSt in
                if full && x_showRetract st then
                  let* so := sortOf k in
                  ret (cat ["r:"; s_name so; ">"; s_name x; "("; s; ")"])
                else ret s
            | None => ret s
            end in
          if negb (is_mix o) then
            let* l := mapM (fun '(k, r) => arg k r) (combine ks (t_retract d)) in
            ret (cat [o_name o; "("; join ", " l; ")"])
          else
          let* at' := getAttr o in
          if a_assoc at' && starts_hole o && ends_hole o then
            let* xs := assocSubs t o in
            let mid := (o_pieces o)!!1 in
            if sempty mid && full then
              let* ps := mapM (fun x =>
                let* s := strT_ n false x in
                let* dx := getT x in
                ret (if t_isComposite dx then parens s else s)) xs in
              ret (join " " ps)
            else
              let* ps := mapM (fun x =>
                let* s := strT_ n true x in
                let* dx := getT x in
                ret (match t_head dx with
                     | HOp p => if negb (o_const p) && is_mix p then parens s else s
                     | _ => s
                     end)) xs in
              ret (join (if sempty mid then " " else cat [" "; mid; " "]) ps)
          else
            let clean := clean_name o in
            let* r := foldM (fun r '(k, (rt, piece)) =>
              let* sub := arg k rt in
              let* dk := getT k in
              let* sub :=
                match t_head dk with
                | HOp p =>
                    let pc := clean_name p in
                    if negb (o_const p) && is_mix p && negb (String.eqb pc "==") then
                      let* par :=
                        if String.eqb pc "and" || String.eqb clean "==" then ret full
                        else if full then
                          let* pa := getAttr p in ret (negb (a_prio pa <? a_prio at')%Z)
                        else ret true in
                      ret (if (par : bool) then parens sub else sub)
                    else ret sub
                | _ => ret sub
                end in
              ret (join_hole r sub piece))
              (o_pieces o)!!0 (combine ks (combine (t_retract d) (tl (o_pieces o)))) in
            ret (trim r)
      end
  end.
Definition strT (t : TermId) : M string := gassed (fun n => strT_ n false t).
Definition strFull (t : TermId) : M string := gassed (fun n => strT_ n true t).

(** The tree of a term, one operation on a line. *)
Fixpoint structT_ (n : nat) (s : ModData) (mods : bool) (st : string) (t : TermId) : M string :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar v => ret (cat [st; var_str s v; nl])
      | HOp o =>
          let* os := opStr s o in
          let* ks := subsOf d in
          let* l := mapM (structT_ n s mods (st ^^ "  ")) ks in
          ret (cat ([st; sdrop 3 os; if mods then " in " ^^ nm_str (o_mod o) else ""; nl] ++ l))
      end
  end.
Definition structT (s : ModData) (t : TermId) (mods : bool) : M string :=
  gassed (fun n => structT_ n s mods "" t).

Definition eqnStr (e : Equation) : M string :=
  let n := match e_name e with Some n => "[" ^^ n ^^ "] " | None => "" end in
  let* l := strT (e_left e) in
  let* r := strT (e_right e) in
  match e_cond e with
  | Some c => let* c := strT c in ret (cat [n; "cq "; l; " = "; r; " if "; c])
  | None => ret (cat [n; "eq "; l; " = "; r])
  end.

(** * Variables, search, transformation *)

Fixpoint varsOf_ (n : nat) (acc : list Var) (t : TermId) : M (list Var) :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar v => ret (addnew var_eqb v acc)
      | HOp _ => let* ks := subsOf d in foldM (varsOf_ n) acc ks
      end
  end.
Definition varsOf (t : TermId) (acc : list Var) : M (list Var) := gassed (fun n => varsOf_ n acc t).
Definition isGround (t : TermId) : M bool := fmap is_nil (varsOf t []).

Fixpoint hasOpT_ (n : nat) (key : string) (t : TermId) : M bool :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar _ => ret false
      | HOp o => if is_key o key then ret true else let* ks := subsOf d in anyM (hasOpT_ n key) ks
      end
  end.
Definition hasOpT (key : string) (t : TermId) : M bool := gassed (fun n => hasOpT_ n key t).

(** Rebuild a term over [s] with changed operations and variables. *)
Fixpoint mapT_ (n : nat) (s : ModData) (fo : Op -> M Op) (fv : Srt -> Srt) (t : TermId) : M TermId :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar v => let* w := reSort v (fv (w_sort v)) in tVar w
      | HOp o =>
          let* o := fo o in
          let* ks := subsOf d in
          let* ks := mapM (mapT_ n s fo fv) ks in
          mkT s o ks
      end
  end.
Definition mapT (s : ModData) (fo : Op -> M Op) (fv : Srt -> Srt) (t : TermId) : M TermId :=
  gassed (fun n => mapT_ n s fo fv t).

(** A copy of an operation, with [frm] replaced by [to] as its identity. *)
Definition copy_with (frm to : Op) (o : Op) : M Op :=
  let* p := copyOp o in
  let f := option_map (fun i => if op_eqb i frm then to else i) in
  modAttr p (fun a => upd_a_id f (upd_a_implicitId f a)) ;;
  ret p.

Fixpoint chOpT_ (n : nat) (s : ModData) (frm to : Op) (t : TermId) : M TermId :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar v => tVar v
      | HOp o =>
          let* p := if op_eqb o frm then ret to else copy_with frm to o in
          let* ks := subsOf d in
          let* ks := mapM (chOpT_ n s frm to) ks in
          mkT s p ks
      end
  end.
Definition chOpT (s : ModData) (frm to : Op) (t : TermId) : M TermId :=
  gassed (fun n => chOpT_ n s frm to t).

(** * Substitutions *)

Definition Subst := list (Var * TermId).

Definition same_uid (a b : Var) : bool := w_uid a =? w_uid b.
(** Look up by identity of the variable, or by name and sort. *)
Definition by_id (h : Subst) (v : Var) : option TermId := lookupP same_uid h v.
Definition by_eq (h : Subst) (v : Var) : option TermId := lookupP var_eqb h v.
Definition subst_get (h : Subst) (v : Var) : option TermId := or_else (by_id h v) (by_eq h v).
(** Java's [Hashtable.put], keyed by the identity of the variable. *)
Definition subst_put (h : Subst) (v : Var) (t : TermId) : Subst := putP same_uid h v t.

(** The first overloaded operation that needs no retract. *)
Definition minimumTerm (s : ModData) (o : Op) (sid : nat) : M (option TermId) :=
  let try p :=
    let* r := tryOpt (mkShared (Some s) p sid) in
    match r with
    | Some t => let* b := needRetract t in ret (if (b : bool) then None else Some t)
    | None => ret None
    end in
  let* pool := compatOps s o in
  if length pool <=? 1 then try (hd o pool) else firstM try pool.
Definition minimumOr (s : ModData) (o : Op) (sid : nat) : M TermId :=
  let* r := minimumTerm s o sid in
  match r with Some m => ret m | None => mkShared (Some s) o sid end.

(** The sort that [~setsort~] gives to a term, if it is allowed. *)
Definition cast_sort (s : ModData) (cur want : Srt) : option Srt :=
  if is_sub s cur want then Some cur
  else if is_sub s want cur || is_some (can_apply s want cur) || common_super s want cur then Some want
  else None.

Fixpoint substT_ (n : nat) (s : ModData) (h : Subst) (t : TermId) : M TermId :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar v =>
          match subst_get h v with
          | Some r =>
              let* rd := getT r in
              match t_head rd with
              | HVar w => tVar w
              | HOp o => mkShared (Some s) o (t_subs rd)
              end
          | None => tVar v
          end
      | HOp o =>
          let* ks := subsOf d in
          let* ks := mapM (substT_ n s h) ks in
          let* isR := is_retract o in
          if (isR : bool) then
            let* so := sortOf ks!!0 in
            if is_sub s so (o_res o) then ret ks!!0 else mkT s o ks
          else
          let* cast := if is_key o keySetsort then is_sys_op o else ret false in
          if (cast : bool) then
            let r := ks!!1 in
            let* d0 := getT ks!!0 in
            let name := match t_head d0 with HOp p => o_name p | HVar v => w_name v end in
            match sort_named s name with
            | [] => fail ETerm ("unknown sort " ^^ name)
            | want :: _ =>
                let* so := sortOf r in
                match cast_sort s so want with
                | Some x => modT r (set_t_sort x) ;; ret r
                | None => fail ETerm (cat ["Sort casting error when cast "; s_name so; " to "; name])
                end
            end
          else let* sid := newSubs ks in minimumOr s o sid
      end
  end.
Definition substT (s : ModData) (h : Subst) (t : TermId) : M TermId := gassed (fun n => substT_ n s h t).

(** Java's [getMatch(pattern, sig)]: matching without axioms. *)
Fixpoint plainMatch_ (n : nat) (s : ModData) (t p : TermId) : M (option Subst) :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* dp := getT p in
      let* d := getT t in
      match t_head dp, t_head d with
      | HVar v, h =>
          if negb (srt_eqb (t_sort d) (t_sort dp) || is_sub s (t_sort d) (t_sort dp)
                   || common_super s (t_sort d) (t_sort dp)) then ret None else
          match h with
          | HOp o =>
              let* r := tryOpt (mkShared (Some s) o (t_subs d)) in
              ret (Some (match r with Some r => [(v, r)] | None => [] end))
          | HVar w => let* x := tVar w in ret (Some [(v, x)])
          end
      | _, HVar _ => ret None
      | HOp q, HOp o =>
          if negb (op_eqb q o) then ret None else
          let* ks := subsOf d in
          let* ps := subsOf dp in
          let* r := loopM (fun r '(k, p) =>
            let* m := plainMatch_ n s k p in
            match m with
            | None => ret (Done tt)
            | Some m =>
                loopM (fun r '(v, x) =>
                  match by_eq r v with
                  | None => ret (Next (r ++ [(v, x)]))
                  | Some y => let* b := eqT x y in ret (if (b : bool) then Next r else Done tt)
                  end) r m
            end) [] (combine ks ps) in
          ret (match r with Next r => Some r | Done _ => None end)
      end
  end.
Definition plainMatch (s : ModData) (t p : TermId) : M (option Subst) :=
  gassed (fun n => plainMatch_ n s t p).

(** * Equations *)

Definition eqnEq (a b : Equation) : M bool :=
  if eqn_eqb_uid a b then ret true else
  andM (eqT (e_left a) (e_left b)) (andM (eqT (e_right a) (e_right b))
    (match e_cond a, e_cond b with
     | Some x, Some y => eqT x y
     | None, None => ret true
     | _, _ => ret false
     end)).
Definition hasEqn (l : list Equation) (e : Equation) : M bool := anyM (fun x => eqnEq x e) l.

Definition newEqn (left right : TermId) (cond : option TermId) (info : string) : M Equation :=
  let* u := newUid in ret (mkEqn (S u) left right cond info None "" 0).

(** Where an equation was written. *)
Definition at_home (home : string) (line : nat) (e : Equation) : Equation :=
  set_e_home home (set_e_line line e).
Definition home_of (e : Equation) : Equation -> Equation := at_home (e_home e) (e_line e).

(** A new equation with name and information of [e]; the condition is
    changed last. *)
Definition eqn_mapM (f : TermId -> M TermId) (e : Equation) : M Equation :=
  let* l := f (e_left e) in
  let* r := f (e_right e) in
  let* c := omapM f (e_cond e) in
  let* x := newEqn l r c (e_info e) in
  ret (home_of e (set_e_name (e_name e) x)).
