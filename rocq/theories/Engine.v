(** The rewriting engine: matching modulo associativity, commutativity and
    their combination, evaluation strategies, conditional equations, and
    rewriting inside of larger AC or A terms ("special" redexes).  The order
    in which equations, positions and matches are tried is the one of the
    Java class [RewriteEngine]. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util Names State Signature Term Simplify.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Recording rewrites for the browser version *)

(** The first [n] characters of a text that is longer. *)
Definition clip (n : nat) (s : string) : string :=
  if blen s <=? n then s else
  match char_pos n s with Some i => stake i s ^^ " ..." | None => s end.
Definition short : string -> string := clip 1500.

(** Begin a rewrite of [t]; the result names it. *)
Definition recOpen (kind : string) (t : TermId) : M (option nat) :=
  let* r := gets s_rec in
  if negb (c_on r) then ret None else
  let i := arr_size (c_nodes r) in
  if c_full r then ret (Some rec_limit) else
  if rec_limit <=? i then modRec (set_c_full true) ;; ret (Some rec_limit) else
  let* x := strT t in
  modRec (fun r => upd_c_nodes (fun a => arr_push a (mkNode (c_depth r) kind (short x) None "" [] "" "" ""))
                     (upd_c_depth S r)) ;;
  ret (Some i).

Definition rec_node (r : Recorder) (i : nat) : option RecNode :=
  if i <? arr_size (c_nodes r) then arr_get (c_nodes r) i else None.
Definition rec_mod (i : nat) (f : RecNode -> RecNode) : Recorder -> Recorder :=
  upd_c_nodes (fun a => if i <? arr_size a then arr_modify a i f else a).

(** It is finished, with this result. *)
Definition recClose (i : option nat) (t : TermId) : M unit :=
  match i with
  | None => ret tt
  | Some k =>
      let* r := gets s_rec in
      match rec_node r k with
      | None => ret tt
      | Some n =>
          let* x := strT t in
          modRec (fun r => rec_mod k (set_d_result (short x)) (set_c_depth (d_depth n) (set_c_closed i r)))
      end
  end.

(** It did not take place after all. *)
Definition recDrop (i : option nat) : M unit :=
  match i with
  | None => ret tt
  | Some k => modRec (fun r =>
      match rec_node r k with
      | Some n => upd_c_nodes (fun a => arr_cut a k) (set_c_depth (d_depth n) (set_c_full false r))
      | None => r
      end)
  end.

Definition recRule (i : option nat) (e : Equation) (h : Subst) : M unit :=
  match i with
  | None => ret tt
  | Some k =>
      let* x := eqnStr e in
      let* l := mapM (fun '(v, t) => let* y := strT t in ret (w_name v, short y)) h in
      modRec (rec_mod k (fun n => set_d_eqn (Some e) (set_d_text x (set_d_binds l n))))
  end.

Definition recRight (i : option nat) (t : TermId) : M unit :=
  match i with
  | None => ret tt
  | Some k => let* x := strT t in modRec (rec_mod k (set_d_right (short x)))
  end.

(** Note what the whole expression has become. *)
Definition recWhole (t : TermId) : M unit :=
  let* r := gets s_rec in
  match (if c_on r then c_closed r else None) with
  | None => ret tt
  | Some k =>
      match rec_node r k with
      | None => ret tt
      | Some n =>
          when (d_depth n =? c_depth r) (
            let* x := strT t in
            modRec (fun r => rec_mod k (set_d_whole (short x)) (set_c_closed None r)))
      end
  end.

(** A step without inner steps, if it changes anything. *)
Definition recBuiltin (kind : string) (t r : TermId) : M unit :=
  let* on := recording in
  when on (
    let* a := strT t in
    let* b := strT r in
    when (negb (String.eqb a b)) (
      let* i := recOpen kind t in recClose i r ;; recWhole r)).

(** Stop after as many rewrites as are allowed. *)
Definition countRewrite : M unit :=
  modSt (upd_x_rewrites S) ;;
  let* st := getSt in
  when ((0 <? x_fuel st) && (x_fuel st <? x_rewrites st))
    (fail EOverflow (cat ["stopped after "; show_nat (x_fuel st);
                          " rewrites, there might be an infinite reduction."])).

Record Engine := mkEngine {
  g_s : ModData;
  g_rules : SM.t (list Equation);
  (** equations by the name of the operation on top of the left side,
      followed by [g_retracts] and [g_varRules] *)
  g_retracts : list Equation;
  g_varRules : list Equation
}.

Definition newEngine (m : ModId) : M Engine :=
  let* s := getMod m in
  let* p := foldM (fun '(rules, rets, vars) e =>
    let* masked := if is_nil (m_mask s) then ret false else hasEqn (m_mask s) e in
    if (masked : bool) then ret (rules, rets, vars) else
    let* l := getT (e_left e) in
    match t_head l with
    | HOp o =>
        let rules := SM.add (o_name o) (e :: odflt [] (sm_get (o_name o) rules)) rules in
        let* r := is_retract o in
        ret (rules, if (r : bool) then e :: rets else rets, vars)
    | HVar _ => ret (rules, rets, e :: vars)
    end) (SM.empty _, [], []) (m_eqs s) in
  let '(rules, rets, vars) := p in
  let rets := rev rets in
  let vars := rev vars in
  ret (mkEngine s (SM.map (fun l => rev l ++ rets ++ vars) rules) rets vars).

Definition rulesFor (g : Engine) (n : string) : list Equation :=
  match sm_get n (g_rules g) with Some l => l | None => g_retracts g ++ g_varRules g end.

Definition cleanCache : M unit :=
  modify (fun s => set_s_cache (SM.empty _) (set_s_cacheSize 0 (set_s_steps [] s))).

(** 1 for true, 0 for false, -1 for anything else. *)
Fixpoint boolValue_ (n : nat) (t : TermId) : M Z :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar _ => ret (-1)%Z
      | HOp o =>
          let* ks := subsOf d in
          if is_key o keyTrue then ret 1%Z
          else if is_key o keyFalse then ret 0%Z
          else if is_key o keyAnd then
            let* a := boolValue_ n ks!!0 in
            if (a =? 0)%Z then ret 0%Z else if (a =? 1)%Z then boolValue_ n ks!!1 else ret (-1)%Z
          else if is_key o keyOr then
            let* a := boolValue_ n ks!!0 in
            if (a =? 1)%Z then ret 1%Z else if (a =? 0)%Z then boolValue_ n ks!!1 else ret (-1)%Z
          else if is_key o keyNot then
            let* a := boolValue_ n ks!!0 in
            ret (if (a =? 1)%Z then 0%Z else if (a =? 0)%Z then 1%Z else (-1)%Z)
          else ret (-1)%Z
      end
  end.
Definition boolValue (t : TermId) : M Z := gassed (fun n => boolValue_ n t).
Definition holdsValue (t : TermId) : M bool := fmap (fun v => (v =? 1)%Z) (boolValue t).

Record Redex := mkRedex { rx_point : TermId; rx_term : TermId; rx_pos : nat }.

(** A match of a part of an associative term, with what is left over: for AC
    the arguments not matched, for A what stands before and after. *)
Record PartMatch := mkPart {
  pm_subst : Subst;
  pm_rest : list TermId;
  pm_before : option TermId;
  pm_after : option TermId
}.

(** Add the pairs of [b] to [a]; fails on different values. *)
Definition mergeWith (look : Subst -> Var -> option TermId) (eq : TermId -> TermId -> M bool)
    (a b : Subst) : M (option Subst) :=
  let* r := loopM (fun r '(v, t) =>
    match look r v with
    | None => ret (Next (subst_put r v t))
    | Some u => let* same := eq t u in ret (if (same : bool) then Next r else Done tt)
    end) a b in
  ret (match r with Next r => Some r | Done _ => None end).
Definition mergeSubst : Subst -> Subst -> M (option Subst) := mergeWith by_eq eqT.
Definition mergeById : Subst -> Subst -> M (option Subst) := mergeWith by_id eqT.
(** Only the original pairs of [a] are compared. *)
Definition combineSubst (a b : Subst) : M (option Subst) :=
  mergeWith (fun _ => by_eq a) (fun t u => eqT u t) a b.

Fixpoint combineAll (l : list (list Subst)) : M (list Subst) :=
  match l with
  | [] => ret []
  | [x] => ret x
  | x :: xs =>
      let* ys := combineAll xs in
      let* r := mapM (fun a => mapM (combineSubst a) ys) x in
      ret (flat_map (flat_map olist) r)
  end.

(** * Splitting the arguments of associative operations

    [None] stands for a piece that cannot be built. *)

Definition Pieces := list (option TermId).

Definition joinPiece (s : ModData) (o : Op) (a b : option TermId) : M (option TermId) :=
  match a, b with
  | Some a, Some b => let* sid := newSubs [a; b] in minimumTerm s o sid
  | _, _ => ret None
  end.
Definition joinPieces (s : ModData) (o : Op) (l : list TermId) : M (option TermId) :=
  match l with
  | [] => ret None
  | x :: xs => foldM (fun a b => joinPiece s o a (Some b)) (Some x) xs
  end.

Section Splits.
  Variable s : ModData.
  Variable o : Op.

  Definition only_piece (data : list TermId) : M (list Pieces) :=
    if is_nil data then ret [] else let* x := joinPieces s o data in ret [[x]].

  Fixpoint splitsA (data pats : list TermId) {struct pats} : M (list Pieces) :=
    match pats with
    | [] => ret []
    | p :: ps =>
        if is_nil ps then only_piece data
        else if S (length ps) =? length data then ret [map Some data]
        else if length data <? S (length ps) then ret []
        else
          let* v := isVarT p in
          if negb v then
            let* r := splitsA (tl data) ps in ret (map (cons (hd_error data)) r)
          else
            let* p := foldM (fun '(acc, out) i =>
              let* acc := if i =? 0 then ret (nth_error data 0) else joinPiece s o acc (nth_error data i) in
              let* r := splitsA (skipn (S i) data) ps in
              ret (acc, out ++ map (cons acc) r)) (None, []) (seq 0 (length data - length ps + 1)) in
            ret (snd p)
    end.

  (** All ordered choices of [n] elements, with the rest. *)
  Fixpoint choices (n : nat) (data : list TermId) : list (list TermId * list TermId) :=
    match n with
    | 0 => []
    | S m =>
        if length data <=? n then [] else
        flat_map (fun '(i, x) =>
          let d := erase_nth i data in
          if m =? 0 then [([x], d)] else map (fun '(p, r) => (x :: p, r)) (choices m d)) (zipi data)
    end.

  Fixpoint splitsAC (data pats : list TermId) {struct pats} : M (list Pieces) :=
    match pats with
    | [] => ret []
    | p :: ps =>
        if is_nil ps then only_piece data
        else if length data <? S (length ps) then ret []
        else
          let* v := isVarT p in
          if negb v then
            let* r := mapM (fun '(i, x) =>
              let* r := splitsAC (erase_nth i data) ps in ret (map (cons (Some x)) r)) (zipi data) in
            ret (List.concat r)
          else
            let* r := mapM (fun i => mapM (fun '(c, d) =>
              let* t := joinPieces s o c in
              let* r := splitsAC d ps in
              ret (map (cons t) r)) (choices i data)) (seq 0 (length data - length ps + 1)) in
            ret (List.concat (List.concat r))
    end.

  (** Java's [getAMatchPossibleHelp]. *)
  Fixpoint windowSplits (data pats : list TermId) {struct pats} : M (list (list TermId)) :=
    match pats, data with
    | [], [] => ret [[]]
    | p :: ps, d :: ds =>
        let* v := isVarT p in
        if negb v then let* r := windowSplits ds ps in ret (map (cons d) r)
        else
          let* r := mapM (fun j =>
            let* r := tryOpt (
              let* t := foldM (fun t x => mkT s o [t; x]) d (firstn j ds) in
              let* r := windowSplits (skipn (S j) data) ps in
              ret (map (cons t) r)) in
            ret (odflt [] r)) (range 1 (length data + 1 - length pats)) in
          ret (List.concat r)
    | _, _ => ret []
    end.
End Splits.

(** * Matching and reduction

    The functions below call each other through the record [Rec]; the knot is
    tied after the last of them. *)

Record Rec := mkRec {
  nfR : ModId -> TermId -> M TermId;
  reduceR : TermId -> M TermId;
  matchR : TermId -> TermId -> M (option Subst);
  allR : TermId -> TermId -> M (list Subst);
  redexR : TermId -> nat -> M (option Redex);
  specialR : TermId -> nat -> M (option Redex)
}.

Definition cache_limit : nat := 100 * 1000.
Definition hline : string := "................................".

Section Engine.
  Variable g : Engine.
  Variable R : Rec.
  Let s := g_s g.

  (** Bind a variable of sort [vs] to a copy of the term with data [d]. *)
  Definition bindVar (v : Var) (vs : Srt) (d : TermData) : M (option Subst) :=
    match t_head d with
    | HOp o =>
        let* isR := is_retract o in
        if (isR : bool) && negb (is_sub s (o_args o)!!0 vs) then ret None else
        let* r := tryOpt (mkShared (Some s) o (t_subs d)) in
        ret (Some (match r with Some r => [(v, r)] | None => [] end))
    | HVar w => let* x := tVar w in ret (Some [(v, x)])
    end.

  Definition matchPieces (pats : list TermId) (c : Pieces) : M (option Subst) :=
    let* r := loopM (fun r '(p, t) =>
      let* t := need t in
      let* pd := getT p in
      let next (x : option Subst) := ret (match x with Some r => Next r | None => Done tt end) in
      match t_head pd with
      | HVar v =>
          let* so := sortOf t in
          if negb (is_sub s so (t_sort pd)) then next None else
          match by_id r v with
          | None => next (Some (subst_put r v t))
          | Some u => let* b := eqS (nfR R) s u t in next (if (b : bool) then Some r else None)
          end
      | _ =>
          let* m := matchR R t p in
          match m with
          | None => next None
          | Some m => let* x := mergeWith by_id (eqS (nfR R) s) r m in next x
          end
      end) [] (combine pats c) in
    ret (match r with Next r => Some r | Done _ => None end).

  (** Two arguments and two patterns, in both orders. *)
  Definition matchBoth (a b p q : TermId) : M (option Subst) :=
    let two x y p q :=
      let* m := matchR R x p in
      match m with
      | None => ret None
      | Some m => let* n := matchR R y q in
                  match n with None => ret None | Some n => combineSubst m n end
      end in
    let* r := two a b p q in
    match r with Some _ => ret r | None => two a b q p end.

  (** Assign the arguments one by one to the patterns, first success. *)
  Fixpoint matchEach (pats data : list TermId) (k : Subst -> M (option Subst)) : M (option Subst) :=
    match pats with
    | [] => k []
    | p :: ps =>
        firstM (fun '(i, x) =>
          let* m := matchR R x p in
          match m with
          | None => ret None
          | Some m =>
              matchEach ps (erase_nth i data) (fun r =>
                let* c := combineSubst r m in
                match c with Some c => k c | None => ret None end)
          end) (zipi data)
    end.

  (** Match all arguments of an AC operation. *)
  Definition matchAC (o : Op) (data pats : list TermId) : M (option Subst) :=
    match pats, data with
    | [pa; pb], [a; b] => matchBoth a b pa pb
    | [pa; pb], _ :: _ :: _ =>
        let* bv := isVarT pb in
        let '(p1, p2) := if (bv : bool) then (pb, pa) else (pa, pb) in
        let* d1 := getT p1 in
        match t_head d1 with
        | HOp _ => ret None
        | HVar v =>
            let* same := eqT p1 p2 in
            if (same : bool) then
              (* the pattern [X + X]: pair up the arguments *)
              let* (one, two) := foldM (fun '(one, two) t =>
                let* j := findIdxM (eqT t) one in
                ret (match j with
                     | Some j => (erase_nth j one, two ++ [t])
                     | None => (one ++ [t], two)
                     end)) ([], []) data in
              match one, two with
              | [], t :: two =>
                  let* t := foldM (fun t x => mkT s o [t; x]) t two in ret (Some [(v, t)])
              | _, _ => ret None
              end
            else
              firstM (fun '(i, x) =>
                let* r := matchR R x p2 in
                match r with
                | None => ret None
                | Some r =>
                    let* t := joinPieces s o (erase_nth i data) in
                    let* t := need t in
                    match by_eq r v with
                    | None => ret (Some (subst_put r v t))
                    | Some u => let* b := eqS (nfR R) s u t in ret (if (b : bool) then Some r else None)
                    end
                end) (zipi data)
        end
    | p0 :: _ :: _ :: _, d0 :: _ =>
        if negb (length data =? length pats) then ret None else
        let* d := getT p0 in
        let* all := if t_isVar d then allM (eqT p0) pats else ret false in
        match t_head d, all with
        | HVar v, true =>
            let* b := allM (eqT d0) data in ret (if (b : bool) then Some [(v, d0)] else None)
        | _, _ => matchEach pats data (fun s => ret (Some s))
        end
    | _, _ => ret None
    end.

  Definition modulo_ok (o : Op) (a : OpAttr) (dp : TermData) : M bool :=
    if is_hidden (o_res o) && (a_assoc a || a_comm a) then allBehavioral (t_parent dp) else ret true.

  (** Match the term [t] with the pattern [p]; the first match in the order
      of the original implementation. *)
  Definition getMatchF (t p : TermId) : M (option Subst) :=
    let* d := getT t in
    let* dp := getT p in
    match t_head dp, t_head d with
    | HVar v, _ =>
        if negb (srt_eqb (t_sort d) (t_sort dp) || is_sub s (t_sort d) (t_sort dp)) then ret None
        else bindVar v (t_sort dp) d
    | _, HVar _ => ret None
    | HOp q, HOp o =>
        let* isRet := is_retract q in
        if op_eqb o q || op_less s o q then
          let* a := getAttr o in
          let* ok := modulo_ok o a dp in
          if (ok : bool) && a_assoc a && negb (a_comm a) then
            let* r := tryOpt (
              let* data := assocSubsG s t o in
              let* pats := assocSubsG s p q in
              let* cs := splitsA s o data pats in
              firstM (matchPieces pats) cs) in
            ret (ojoin r)
          else
          let* ks := subsOf d in
          let* ps := subsOf dp in
          if (ok : bool) && a_assoc a && a_comm a then
            let* x := matchR R ks!!0 ps!!0 in
            let* r :=
              match x with
              | None => ret None
              | Some x =>
                  let* y := matchR R ks!!1 ps!!1 in
                  match y with None => ret None | Some y => mergeSubst x y end
              end in
            match r with
            | Some _ => ret r
            | None =>
                let* r := tryOpt (
                  let* data := assocSubsG s t o in
                  let* pats := assocSubsG s p q in
                  matchAC o data pats) in
                ret (ojoin r)
            end
          else if (ok : bool) && a_comm a then matchBoth ks!!0 ks!!1 ps!!0 ps!!1
          else
            let* r := loopM (fun r '(i, (k, p)) =>
              let* m := matchR R k p in
              let* m :=
                match m, a_strategy a with
                | None, Some st =>
                    if memb Z.eqb (- Z.of_nat i)%Z st then
                      let* k := reduceR R k in matchR R k p
                    else ret None
                | _, _ => ret m
                end in
              match m with
              | None => ret (Done tt)
              | Some h => let* x := mergeSubst r h in
                          ret (match x with Some r => Next r | None => Done tt end)
              end) [] (zipi (combine ks ps)) in
            match r with
            | Next r => ret (Some r)
            | Done _ => fmap (@hd_error _) (allR R t p)
            end
        else if (isRet : bool) then
          let* ps := subsOf dp in
          if is_sub s (t_sort d) (o_res q) then
            if srt_eqb (t_sort d) (o_res q) then ret None else matchR R t ps!!0
          else if is_sub s (t_sort d) (o_args q)!!0 then
            match t_parent d with
            | None => ret None
            | Some pr =>
                let* pd := getT pr in
                let* ss := subsOf pd in
                match obind (find_index (Nat.eqb t) ss) (fun i => (t_retract pd)!!i) with
                | Some r => if is_sub s (o_res q) r then matchR R t ps!!0 else ret None
                | None => ret None
                end
            end
          else ret None
        else ret None
    end.

  Definition allMatchesF (t p : TermId) : M (list Subst) :=
    let* d := getT t in
    let* dp := getT p in
    match t_head dp, t_head d with
    | HVar v, _ =>
        if negb (srt_eqb (t_sort d) (t_sort dp) || is_sub s (t_sort d) (t_sort dp)) then ret []
        else fmap olist (bindVar v (t_sort dp) d)
    | _, HVar _ => ret []
    | HOp q, HOp o =>
        if negb (op_eqb o q || op_less s o q) then ret [] else
        let* a := getAttr o in
        let* ok := modulo_ok o a dp in
        if (ok : bool) && a_assoc a then
          let* pats := assocSubsG s p q in
          let* cs := tryOpt (
            let* data := assocSubsG s t o in
            if a_comm a then splitsAC s o data pats else splitsA s o data pats) in
          (* an error ends the search, and keeps what was found *)
          let* r := loopM (fun out c =>
            let* m := tryOpt (
              let* l := loopM (fun l '(p, x) =>
                let* x := need x in
                let* m := allR R x p in
                ret (if is_nil m then Done tt else Next (m :: l))) [] (combine pats c) in
              match l with Next l => combineAll (rev l) | Done _ => ret [] end) in
            ret (match m with Some m => Next (out ++ m) | None => Done out end)) [] (odflt [] cs) in
          ret (match r with Next out | Done out => out end)
        else
          let* ks := subsOf d in
          let* ps := subsOf dp in
          if (ok : bool) && a_comm a then
            let pair i j :=
              let* x := allR R ks!!0 ps!!i in
              let* y := allR R ks!!1 ps!!j in
              combineAll [x; y] in
            let* x := pair 0 1 in
            let* y := pair 1 0 in
            ret (x ++ y)
          else if is_nil ps then ret [[]]
          else let* l := mapM (fun '(k, p) => allR R k p) (combine ks ps) in combineAll l
    end.

  (** ** Parts of associative terms *)

  (** What the search below changes: the patterns by their number of
      candidates, the candidates of each pattern, and the arguments that are
      left. *)
  Record Disp := mkDisp {
    q_count : list (list TermId);
    q_lists : list (list (TermId * Subst));
    q_left : list TermId
  }.

  (** Assign the pattern with the fewest candidates first.  As in the
      original, a failed attempt does not take all of its changes back. *)
  Fixpoint dispatch (n : nat) (cands : list (TermId * nat)) (ref : Subst) (q : Disp)
      : M (option Subst * Disp) :=
    match n with
    | 0 => ret (None, q)
    | S n =>
        if negb (is_nil (q_count q)!!0) then ret (None, q) else
        match find_index (fun l => negb (is_nil l)) (q_count q) with
        | None => ret (Some [], q)
        | Some i =>
            let pat := ((q_count q)!!i)!!0 in
            let q := mkDisp (modify_nth i (@tl _) (q_count q)) (q_lists q) (q_left q) in
            match find (fun p => fst p =? pat) cands with
            | None => ret (None, q)
            | Some (_, mine) =>
                let others := filter (fun p => negb (fst p =? pat)) cands in
                let* r := loopM (fun q '(t, m) =>
                  let* mid := mergeSubst ref m in
                  match mid with
                  | None => ret (Next q)
                  | Some mid =>
                      let* k := findIdxM (eqT t) (q_left q) in
                      let left := match k with Some k => erase_nth k (q_left q) | None => q_left q end in
                      let* q := foldM (fun q '(p, l) =>
                        let cs := (q_lists q)!!l in
                        let* k := findIdxM (fun x => eqT t (fst x)) cs in
                        ret (match k with
                             | None => q
                             | Some k =>
                                 let size := length cs in
                                 let drop (c : list TermId) :=
                                   match find_index (Nat.eqb p) c with
                                   | Some j => erase_nth j c | None => c end in
                                 mkDisp (modify_nth (size - 1) (fun c => c ++ [p])
                                           (modify_nth size drop (q_count q)))
                                   (set_nth l (erase_nth k cs) (q_lists q)) (q_left q)
                             end)) (mkDisp (q_count q) (q_lists q) left) others in
                      let* (r, q) := dispatch n others mid q in
                      let* r := match r with Some r => mergeById r m | None => ret None end in
                      ret (match r with
                           | Some r => Done (r, q)
                           | None => Next (mkDisp (q_count q) (q_lists q) (q_left q ++ [t]))
                           end)
                  end) q (q_lists q)!!mine in
                ret (match r with Done (r, q) => (Some r, q) | Next q => (None, q) end)
            end
        end
    end.

  (** Match the pattern with some of the arguments of an AC term. *)
  Definition partAC (t p : TermId) : M (option PartMatch) :=
    let* d := getT t in
    let* dp := getT p in
    match t_head d, t_head dp with
    | HOp o, HOp q =>
        if negb (op_eqb o q) then ret None else
        let* r := tryOpt (
          let* data := assocSubsG s t o in
          let* pats := assocSubsG s p o in
          let* twice :=
            match pats with
            | [pa; pb] =>
                let* da := getT pa in
                match t_head da with
                | HVar v =>
                    let* same := eqT pa pb in
                    if (same : bool) then
                      firstM (fun '(i, x) => firstM (fun j =>
                        let* b := eqT x data!!j in
                        ret (if (b : bool) then
                               Some (mkPart [(v, x)] (erase_nth i (erase_nth j data)) None None)
                             else None)) (range (S i) (length data))) (zipi data)
                    else ret None
                | _ => ret None
                end
            | _ => ret None
            end in
          match twice with
          | Some _ => ret twice
          | None =>
              let* lists := mapM (fun p =>
                let* l := mapM (fun x =>
                  let* m := matchR R x p in ret (match m with Some m => [(x, m)] | None => [] end)) data in
                ret (List.concat l)) pats in
              let count := fold_left (fun c '(p, l) => modify_nth (length l) (fun c => c ++ [p]) c)
                             (combine pats lists) (repeat [] (S (length data))) in
              let* (r, q) := dispatch (S (length pats)) (map (fun '(i, p) => (p, i)) (zipi pats)) []
                               (mkDisp count lists data) in
              ret (option_map (fun r => mkPart r (q_left q) None None) r)
          end) in
        ret (ojoin r)
    | _, _ => ret None
    end.

  (** Match a list of terms with as many patterns. *)
  Definition matchRow (l : list (TermId * TermId)) : M (option Subst) :=
    let* r := loopM (fun r '(x, p) =>
      let* m := matchR R x p in
      match m with
      | None => ret (Done tt)
      | Some m => let* c := mergeById r m in
                  ret (match c with Some r => Next r | None => Done tt end)
      end) [] l in
    ret (match r with Next r => Some r | Done _ => None end).

  (** Match the pattern with consecutive arguments of an associative term. *)
  Definition partA (t p : TermId) : M (option PartMatch) :=
    let* d := getT t in
    let* dp := getT p in
    match t_head d, t_head dp with
    | HOp o, HOp q =>
        if negb (op_eqb o q || op_less s o q) then ret None else
        let* r := tryOpt (
          let* data := assocSubsG s t o in
          let* pats := assocSubsG s p q in
          let n := length data in
          let k := length pats in
          let* r := firstM (fun i =>
            let* h := matchRow (combine (slice i (i + k) data) pats) in
            match h with
            | None => ret None
            | Some h =>
                let* b := joinPieces s o (firstn i data) in
                let* a := joinPieces s o (skipn (i + k) data) in
                ret (Some (mkPart h [] b a))
            end) (seq 0 (n + 1 - k)) in
          match r with
          | Some _ => ret r
          | None =>
              (* longer pieces, strictly inside of the term *)
              firstM (fun i => firstM (fun j =>
                let* ls := windowSplits s o (slice i j data) pats in
                firstM (fun l =>
                  fmap ojoin (tryOpt (
                    let* h := matchRow (combine l pats) in
                    match h with
                    | None => ret None
                    | Some h =>
                        let* b := foldOp s o (firstn i data) None in
                        let* a := foldOp s o (skipn j data) None in
                        ret (Some (mkPart h [] (Some b) (Some a)))
                    end))) ls) (range (i + k) n)) (seq 0 n)
          end) in
        ret (ojoin r)
    | _, _ => ret None
    end.

  (** Java's [getCommuntativeMatch]: the arguments in the other order. *)
  Definition swapped (t p : TermId) : M (option Subst) :=
    let* dt := getT t in
    let* dp := getT p in
    match t_head dt, t_head dp with
    | HOp o, HOp q =>
        if negb (op_eqb o q) then ret None else
        let* ks := subsOf dt in
        let* ps := subsOf dp in
        let* a := matchR R ks!!0 ps!!1 in
        let* b := matchR R ks!!1 ps!!0 in
        match a, b with Some a, Some b => mergeSubst a b | _, _ => ret None end
    | _, _ => ret None
    end.

  (** ** Rewriting *)

  (** Lower the sort of a term by equations for retracts. *)
  Definition resort (t : TermId) : M unit :=
    iterM (fun e =>
      let* ld := getT (e_left e) in
      match t_head ld, e_cond e with
      | HOp o, Some c =>
          let* ls := subsOf ld in
          let l := ls!!0 in
          let* so := sortOf t in
          let* v := isVarT l in
          if negb (is_sub s so (o_res o)) && is_sub s so (o_args o)!!0 && v then
            let* h := matchR R t l in
            match h with
            | None => ret tt
            | Some h =>
                let* c := substT s h c in
                let* c := reduceR R c in
                let* b := topIs c keyTrue in
                when b (modT t (set_t_sort (o_res o)))
            end
          else ret tt
      | _, _ => ret tt
      end) (g_retracts g).

  Definition isTracing : M bool := let* st := getSt in ret (x_trace st && negb (x_turnoff2Eq st)).

  (** Put the new term in its place and rebuild the terms above. *)
  Definition step (t : TermId) (r : Redex) : M TermId :=
    let* tr := isTracing in
    let finish (x : TermId) : M TermId :=
      when tr (let* a := strT x in putLn ("result: " ^^ a) ;; putLn hline) ;; ret x in
    when tr (let* a := strT t in let* b := strT (rx_point r) in
             putLn ("rewrite target: " ^^ a) ;; putLn ("rewrite point: " ^^ b)) ;;
    modT (rx_term r) (set_t_nocheck true) ;;
    let* pd := getT (rx_point r) in
    match t_parent pd with
    | None => finish (rx_term r)
    | Some p =>
        setKid p (rx_pos r) (rx_term r) ;;
        modT (rx_term r) (set_t_parent (Some p)) ;;
        let* x := repeatM (fun c =>
          let* d := getT c in
          match t_head d with
          | HVar _ => ret (Done t)
          | HOp o =>
              let* m := minimumTerm s o (t_subs d) in
              match m, t_parent d with
              | None, _ => ret (Done t)
              | Some m, None => ret (Done m)
              | Some m, Some q =>
                  let* ks := kids q in
                  match find_index (Nat.eqb c) ks with
                  | Some i => setKid q i m ;; modT m (set_t_parent (Some q))
                  | None => ret tt
                  end ;;
                  ret (Next q)
              end
          end) p in
        finish x
    end.

  (** Reduce to normal form. *)
  Definition reduceF (t : TermId) : M TermId :=
    let* st := getSt in
    let n := x_depth st in
    if x_maxDepth st <? n then out_of_gas else
    modSt (set_x_depth (S n)) ;;
    let* idx := strT t in
    let* hit := gets (fun st => sm_get idx (s_cache st)) in
    let* r :=
      match hit with
      | None => ret t
      | Some c =>
          let* a := sortOf c in
          let* b := sortOf t in
          if srt_eqb a b || less_sort s a b || less_sort s b a then
            modT c (set_t_parent None) ;; recBuiltin "seen" t c ;; ret c
          else ret t
      end in
    let next r :=
      let* x := redexR R r 0 in
      match x with Some _ => ret x | None => specialR R r 0 end in
    let simp r :=
      let* y := simplify s r in
      recBuiltin "builtin" r y ;;
      let* x := next y in
      ret (y, x) in
    let settle r :=
      let* x := next r in
      match x with
      | Some _ => ret (r, x)
      | None => simp r
      end in
    let* x := next r in
    let changed := is_some x in
    let* p := if changed then ret (r, x)
              else simp r in
    let* r := repeatM (fun '(r, x) =>
      match x with
      | None => ret (Done r)
      | Some rx =>
          let* r := step r rx in
          resort r ;;
          recWhole r ;;
          fmap Next (settle r)
      end) p in
    when changed (
      let* size := gets s_cacheSize in
      when (cache_limit <? size) (modify (fun s => set_s_cache (SM.empty _) (set_s_cacheSize 0 s))) ;;
      when (slen idx <? 300) (
        let* x := strT r in
        modify (fun s => upd_s_cache (SM.add idx r) (upd_s_cacheSize (fun k => k + slen x) s)))) ;;
    modSt (set_x_depth n) ;;
    ret r.

  (** A copy without parent that shares the subterms. *)
  Definition localCopy (t : TermId) : M TermId :=
    let* d := getT t in allocT (set_t_parent None d).

  (** Is the hidden term below an operation that is not congruent? *)
  Definition blocked (d : TermData) : M bool :=
    if negb (is_hidden (t_sort d)) then ret false else
    repeatM (fun cur =>
      match cur with
      | None => ret (Done false)
      | Some p =>
          let* pd := getT p in
          if negb (is_hidden (t_sort pd)) then ret (Done false) else
          match t_head pd with
          | HOp o => let* a := getAttr o in
                     ret (if a_behavioral a then Next (t_parent pd) else Done true)
          | _ => ret (Next (t_parent pd))
          end
      end) (t_parent d).

  (** Does the condition hold after the substitution? *)
  Definition holds (c : option TermId) (h : Subst) (copy : bool) : M bool :=
    match c with
    | None => ret true
    | Some c =>
        let* c := substT s h c in
        let* c := if copy then copyT (Some s) c else ret c in
        let* c := reduceR R c in
        holdsValue c
    end.

  Definition tryRule (t : TermId) (pos : nat) (e : Equation) : M (option Redex) :=
    let* h := matchR R t (e_left e) in
    match h with
    | None => ret None
    | Some h =>
    let* mark := recOpen "eq" t in
    recRule mark e h ;;
    let drop : M (option Redex) := recDrop mark ;; ret None in
    let* ok := holds (e_cond e) h true in
    if negb ok then drop else
    let* rhs := tryOpt (substT s h (e_right e)) in
    match rhs with
    | None => drop
    | Some rhs =>
    let* rd := getT rhs in
    let* rhs :=
      match t_head rd with
      | HOp o =>
          let* m := minimumOr s o (t_subs rd) in
          let* ms := sortOf m in
          when (is_sub s (t_sort rd) ms || negb (is_sub s ms (t_sort rd))) (modT m (set_t_sort (t_sort rd))) ;;
          ret m
      | _ => ret rhs
      end in
    let* tr := isTracing in
    let use : M string :=
      let* x := eqnStr e in
      ret ("use: " ^^ (if is_some (e_name e) then trim x else trim (sdrop 3 x))) in
    let say (l : list string) : M unit := when tr (iterM putLn l) in
    let* input := strT t in
    let* rs := strT rhs in
    let* so := sortOf rhs in
    let* same := andM (eqT rhs t) (let* st := sortOf t in ret (srt_eqb so st)) in
    if (same : bool) then
      when tr (let* u := use in
        say ["warning: non-termination corrected"; "rewrite target: " ^^ input; u;
             "result: " ^^ rs; cat ["take "; rs; " as normal form"]; hline]) ;;
      modSt (set_x_nonterm true) ;;
      drop
    else
    let* steps := gets s_steps in
    if match lookupP String.eqb steps rs with Some x => String.eqb x input | None => false end then
      resort t ;;
      when tr (let* u := use in
        say ["warning: non-termination corrected"; "rewrite target: " ^^ input; u; "result: " ^^ rs;
             cat [rs; " is already rewritten to "; input; ", take "; input; " as normal form"]; hline]) ;;
      modSt (set_x_nonterm true) ;;
      drop
    else
      when tr (let* u := use in
        say ["rewrite target: " ^^ input; u; "result: " ^^ rs; hline]) ;;
      modify (upd_s_steps (fun m => putP String.eqb (if 2 <? length m then [] else m) input rs)) ;;
      countRewrite ;;
      recRight mark rhs ;;
      let* r := reduceR R rhs in
      recClose mark r ;;
      let* sr := sortOf r in
      when (less_sort s so sr) (modT r (set_t_sort so)) ;;
      ret (Some (mkRedex t r pos))
    end
    end.

  (** Look below for the first redex. *)
  Definition descend (f : TermId -> nat -> M (option Redex)) (up : option TermId) (ks : list TermId)
      : M (option Redex) :=
    firstM (fun '(i, k) =>
      let* v := isVarT k in
      if (v : bool) then ret None else
      match up with Some t => modT k (set_t_parent (Some t)) | None => ret tt end ;;
      f k i) (zipi ks).

  (** The first redex, from the top down unless a strategy says otherwise. *)
  Definition redexF (t : TermId) (pos : nat) : M (option Redex) :=
    let* d := getT t in
    match t_head d with
    | HVar _ => ret None
    | HOp o =>
    if t_nocheck d || t_nogcheck d then ret None else
    let* ks := subsOf d in
    let* mark := if is_key o keyMetaEq || is_key o keyMetaNeq then recOpen "compare" t else ret None in
    let drop : M (option Redex) := recDrop mark ;; ret None in
    let new (r : M TermId) : M (option Redex) :=
      let* r := r in recClose mark r ;; ret (Some (mkRedex t r pos)) in
    let value b := new (boolConst s b) in
    let side i := let* k := localCopy ks!!i in reduceR R k in
    let rest : M (option Redex) :=
      let* b := blocked d in
      if (b : bool) then
        let* r := descend (redexR R) None ks in
        match r with Some _ => ret r | None => modT t (set_t_nogcheck true) ;; ret None end
      else
      let* a := getAttr o in
      let* early :=
        match a_strategy a with
        | None => ret None
        | Some st =>
            let* r := loopM (fun _ i =>
              if (i =? 0)%Z then ret (Done None)
              else if (0 <? i)%Z && (Z.to_nat i <=? arity o) then
                let j := Z.to_nat i - 1 in
                let k := ks!!j in
                let* v := isVarT k in
                if (v : bool) then ret (Next tt) else
                modT k (set_t_parent (Some t)) ;;
                let* r := redexR R k j in
                ret (match r with Some _ => Done (Some r) | None => Next tt end)
              else ret (Next tt)) tt st in
            ret (match r with Done x => x | Next _ => Some None end)
        end in
      match early with
      | Some r => ret r
      | None =>
          let* r := firstM (tryRule t pos) (rulesFor g (o_name o)) in
          match r, a_strategy a with
          | None, None =>
              let* r := descend (redexR R) (Some t) ks in
              match r with Some _ => ret r | None => modT t (set_t_nogcheck true) ;; ret None end
          | _, _ => ret r
          end
      end in
    if is_key o keyMetaEq then
      let* a := side 0 in
      let* b := side 1 in
      let* same := eqS (nfR R) s a b in
      if (same : bool) then value true else
      let* st := getSt in
      if negb (x_turnoff2Eq st) then value false else
      let* ground := andM (isGround a) (isGround b) in
      if (ground : bool) then drop else
      let* sa := sortOf a in
      if srt_eqb sa boolSort then (if x_turnoff3Eq st then drop else value false) else
      let* same := andM (eqT a ks!!0) (eqT b ks!!1) in
      if (same : bool) then drop else new (mkT s o [a; b])
    else if is_key o keyMetaNeq then
      let* a := side 0 in
      let* b := side 1 in
      let* same := eqT a b in
      if (same : bool) then value false else
      let* st := getSt in
      let* ok := orM (ret (negb (x_turnoff2Eq st))) (andM (isGround a) (isGround b)) in
      if (ok : bool) then value true else drop
    else if is_key o keyIdEq then let* b := eqT ks!!0 ks!!1 in value b
    else if is_key o keyIdNeq then let* b := eqT ks!!0 ks!!1 in value (negb b)
    else
      let* sys := if starts "~" (o_name o) then is_sys_op o else ret false in
      if (sys : bool) && (is_key o keySort || is_key o keyFinalSort) then
        let* k := if is_key o keySort then ret ks!!0 else reduceR R ks!!0 in
        let* so := sortOf k in
        new (let* p := newOp ("'" ^^ s_name so) [] idSort (Some (s_mod idSort)) in mk0 p [])
      else if (sys : bool) && is_key o keySetsort then
        let* d0 := getT ks!!0 in
        match obind (t_op d0) (fun n => hd_error (sort_named s (o_name n))) with
        | None => rest
        | Some want =>
            let* r := tryOpt (copyT (Some s) ks!!1) in
            match r with
            | None => rest
            | Some r =>
                let* so := sortOf r in
                match cast_sort s so want with
                | Some x => modT r (set_t_sort x)
                | None => ret tt
                end ;;
                new (ret r)
            end
        end
      else rest
    end.

  (** A redex that is only a part of the arguments of an A or AC operation. *)
  Definition specialF (t : TermId) (pos : nat) : M (option Redex) :=
    let* d := getT t in
    match t_head d with
    | HVar _ => ret None
    | HOp o =>
    if t_nocheck d then ret None else
    let* ks := subsOf d in
    let* b := blocked d in
    if (b : bool) then
      let* r := descend (specialR R) None ks in
      match r with Some _ => ret r | None => modT t (set_t_nogcheck true) ;; ret None end
    else
    let* a := getAttr o in
    let rebuild (r : TermId) : M TermId :=
      let* rd := getT r in
      match t_head rd with
      | HOp p => let* x := tryOpt (mkShared (Some s) p (t_subs rd)) in ret (odflt r x)
      | _ => ret r
      end in
    let finish (mark : option nat) (r : TermId) : M (Step unit (option Redex)) :=
      countRewrite ;;
      recRight mark r ;;
      let* r := reduceR R r in
      recClose mark r ;;
      ret (Done (Some (mkRedex t r pos))) in
    let begin (e : Equation) (h : Subst) : M (option nat) :=
      let* mark := recOpen "eq" t in recRule mark e h ;; ret mark in
    let drop mark : M (Step unit (option Redex)) := recDrop mark ;; ret (Next tt) in
    let skip : M (Step unit (option Redex)) := ret (Next tt) in
    let* r := loopM (fun _ e =>
      if a_comm a && a_assoc a then
        let* m := partAC t (e_left e) in
        match m with
        | None => skip
        | Some m =>
            let* rest := if is_nil (pm_rest m) then ret None else fmap Some (foldOp s o (pm_rest m) None) in
            let* mark := begin e (pm_subst m) in
            let* ok := holds (e_cond e) (pm_subst m) false in
            if negb ok then drop mark else
            let* r := substT s (pm_subst m) (e_right e) in
            let* r := rebuild r in
            let* rd := getT r in
            let* r :=
              match rest, t_op rd with
              | Some x, Some _ => let* sid := newSubs [r; x] in minimumTerm s o sid
              | _, _ => ret (Some r)
              end in
            match r with
            | None => recDrop mark ;; ret (Done None)
            | Some r => let* same := eqT r t in if (same : bool) then drop mark else finish mark r
            end
        end
      else if a_comm a then
        let* h := swapped t (e_left e) in
        match h with
        | None => skip
        | Some h =>
            let* mark := begin e h in
            let* ok := holds (e_cond e) h false in
            if negb ok then drop mark else
            let* r := substT s h (e_right e) in
            let* r := rebuild r in
            finish mark r
        end
      else if a_assoc a then
        let* m := partA t (e_left e) in
        match m with
        | None => skip
        | Some m =>
            let* mark := begin e (pm_subst m) in
            let* ok := holds (e_cond e) (pm_subst m) false in
            if negb ok then drop mark else
            let* r := substT s (pm_subst m) (e_right e) in
            let* same := eqT r t in
            if (same : bool) then drop mark else
            let* r := rebuild r in
            let* r := match pm_before m with
                      | Some b => joinPiece s o (Some b) (Some r) | None => ret (Some r) end in
            let* r := match pm_after m with Some b => joinPiece s o r (Some b) | None => ret r end in
            let* r := need r in
            finish mark r
        end
      else skip) tt (if a_comm a || a_assoc a then rulesFor g (o_name o) else []) in
    match r with
    | Done r => ret r
    | Next _ => descend (specialR R) None ks
    end
    end.
End Engine.

(** ** The knot *)

Fixpoint nf_ (n : nat) (m : ModId) (t : TermId) : M TermId :=
  match n with
  | 0 => out_of_gas
  | S n => let* g := newEngine m in reduce_ n g t
  end
with reduce_ (n : nat) (g : Engine) (t : TermId) : M TermId :=
  match n with
  | 0 => out_of_gas
  | S n => reduceF g (mkRec (nf_ n) (reduce_ n g) (match_ n g) (all_ n g) (redex_ n g) (special_ n g)) t
  end
with match_ (n : nat) (g : Engine) (t p : TermId) : M (option Subst) :=
  match n with
  | 0 => out_of_gas
  | S n => getMatchF g (mkRec (nf_ n) (reduce_ n g) (match_ n g) (all_ n g) (redex_ n g) (special_ n g)) t p
  end
with all_ (n : nat) (g : Engine) (t p : TermId) : M (list Subst) :=
  match n with
  | 0 => out_of_gas
  | S n => allMatchesF g (mkRec (nf_ n) (reduce_ n g) (match_ n g) (all_ n g) (redex_ n g) (special_ n g)) t p
  end
with redex_ (n : nat) (g : Engine) (t : TermId) (pos : nat) : M (option Redex) :=
  match n with
  | 0 => out_of_gas
  | S n => redexF g (mkRec (nf_ n) (reduce_ n g) (match_ n g) (all_ n g) (redex_ n g) (special_ n g)) t pos
  end
with special_ (n : nat) (g : Engine) (t : TermId) (pos : nat) : M (option Redex) :=
  match n with
  | 0 => out_of_gas
  | S n => specialF g (mkRec (nf_ n) (reduce_ n g) (match_ n g) (all_ n g) (redex_ n g) (special_ n g)) t pos
  end.

Definition recOf (n : nat) (g : Engine) : Rec :=
  mkRec (nf_ n) (reduce_ n g) (match_ n g) (all_ n g) (redex_ n g) (special_ n g).

Definition normalForm (m : ModId) (t : TermId) : M TermId := gassed (fun n => nf_ n m t).
Definition reduce (g : Engine) (t : TermId) : M TermId := gassed (fun n => reduce_ n g t).
Definition getMatch (g : Engine) (t p : TermId) : M (option Subst) := gassed (fun n => match_ n g t p).
Definition eqIn (s : ModData) (a b : TermId) : M bool := eqS normalForm s a b.
