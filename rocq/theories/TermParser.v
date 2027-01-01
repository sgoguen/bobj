(** Parsing terms with user-defined syntax.

    A chart parser over all segments of the token list, as in the Java class
    [FastTermParser].  Several readings may survive; [parseTerm] picks one by
    priority, retracts, and overloading, or fails. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util Names Float State Signature Term Engine.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** * Choosing between readings *)

(** The priorities on each way from a leaf to the top. *)
Fixpoint branches_ (n : nat) (t : TermId) : M (list (list Z)) :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* d := getT t in
      match t_head d with
      | HVar _ => ret [[]]
      | HOp o =>
          if o_const o then ret [[]] else
          let* a := getAttr o in
          let* ks := subsOf d in
          let* l := mapM (branches_ n) ks in
          ret (map (fun b => b ++ [a_prio a]) (List.concat l))
      end
  end.
Definition branches (t : TermId) : M (list (list Z)) := gassed (fun n => branches_ n t).

Definition less_prio (a b : list (list Z)) : bool :=
  if negb (length a =? length b) then false else
  let ps := flat_map (fun '(l, r) => combine l r) (combine a b) in
  forallb (fun '(x, y) => (x <=? y)%Z) ps && existsb (fun '(x, y) => (x <? y)%Z) ps.

Definition checkRetract (l : list TermId) : M (list TermId) := filterM (fun t => notM (needRetract t)) l.

Definition checkPriority (l : list TermId) : M (list TermId) :=
  let* ps := mapM branches l in
  let ips := zipi ps in
  let r := flat_map (fun '(t, (i, p)) =>
    if existsb (fun '(j, q) => negb (j =? i) && less_prio q p) ips then [] else [t]) (combine l ips) in
  foldM (fun out t =>
    let* d := getT t in
    match t_head d with
    | HVar _ => ret (out ++ [t])
    | HOp o =>
        let* a := getAttr o in
        let p := a_prio a in
        let* x := firstM (fun '(j, u) =>
          let* du := getT u in
          match t_head du with
          | HVar _ => ret None
          | HOp q =>
              let* b := getAttr q in
              ret (if (p <? a_prio b)%Z then Some (Some j)
                   else if (a_prio b <? p)%Z then Some None else None)
          end) (zipi out) in
        ret (match x with
             | Some (Some j) => erase_nth j out ++ [t]
             | Some None => out
             | None => out ++ [t]
             end)
    end) [] r.

(** [a] is [b] read with operations declared later, in the module itself. *)
Fixpoint laterThan_ (n : nat) (s : ModData) (a b : TermId) : M bool :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* da := getT a in
      let* db := getT b in
      match t_head da, t_head db with
      | HVar _, _ => ret false
      | HOp o, HVar v => ret (srt_eqb (o_res o) (w_sort v))
      | HOp o, HOp p =>
          if negb (String.eqb (o_name o) (o_name p) && srt_eqb (o_res o) (o_res p)
                   && list_eqb srt_eqb (o_args o) (o_args p)) then ret false else
          let* x := subsOf da in
          let* y := subsOf db in
          if nm_eqb (m_name s) (o_mod o) && negb (nm_eqb (m_name s) (o_mod p)) then
            allM (fun '(x, y) => orM (laterThan_ n s x y) (eqT x y)) (combine x y)
          else if nm_eqb (o_mod o) (o_mod p) then
            let* r := loopM (fun later '(x, y) =>
              let* l := laterThan_ n s x y in
              if (l : bool) then ret (Next true) else
              let* e := eqT x y in
              ret (if (e : bool) then Next later else Done tt)) false (combine x y) in
            ret (match r with Next b => b | Done _ => false end)
          else ret false
      end
  end.
Definition laterThan (s : ModData) (a b : TermId) : M bool := gassed (fun n => laterThan_ n s a b).

Definition checkOverloading (s : ModData) (l : list TermId) : M (list TermId) :=
  match l with
  | [] => ret []
  | t :: l =>
      let* r := loopM (fun best t =>
        let* a := laterThan s t best in
        if (a : bool) then ret (Next t) else
        let* b := laterThan s best t in
        ret (if (b : bool) then Next best else Done [t; best])) t l in
      ret (match r with Next best => [best] | Done l => l end)
  end.

(** * The chart *)

Record Parser := mkParser {
  p_s : ModData;
  p_id : ModId;
  p_toks : list string;
  p_tok : arr string;
  p_par : arr Z;  (** nesting depth of brackets *)
  p_ops : list Op
}.

Definition newParser (id : ModId) (str : string) : M Parser :=
  let* s := getMod id in
  let toks := tokenize str in
  let opening t := String.eqb t "(" || (m_balanced s && (String.eqb t "{" || String.eqb t "[")) in
  let closing t := String.eqb t ")" || (m_balanced s && (String.eqb t "}" || String.eqb t "]")) in
  let '(par, _) := fold_left (fun '(par, n) t =>
    let n := if closing t then (n - 1)%Z else n in
    (arr_push par n, if opening t then (n + 1)%Z else n)) toks (arr_empty, 0%Z) in
  let ops := fold_left (fun ops o =>
    let words := flat_map (fun t => match t with TStr x => [x] | _ => [] end) (o_prod o) in
    if is_nil words then ops ++ [o]
    else if existsb (fun w => smem w toks) words then
      match find_index (op_less s o) ops with
      | Some k => insert_nth k o ops
      | None => ops ++ [o]
      end
    else ops) (m_ops s) [] in
  ret (mkParser s id toks (arr_of_list toks) par ops).

Definition headR (t : TermId) : M bool := fmap head_retract (getT t).
Definition same_text (a b : TermId) : M bool :=
  let* x := strT a in let* y := strT b in ret (String.eqb x y).
Definition smaller_op (s : ModData) (t x : TermId) : M bool :=
  let* d := getT t in
  let* e := getT x in
  ret (match t_head d, t_head e with HOp o, HOp p => op_less s o p | _, _ => false end).

Definition removable (s : ModData) (t x : TermId) : M bool :=
  let* same := eqIn s t x in
  if (same : bool) then
    let* rx := needRetract x in
    let* rt := needRetract t in
    if (rx : bool) then ret (negb rt) else if (rt : bool) then ret false else smaller_op s t x
  else andM (same_text x t) (andM (needRetract x) (notM (needRetract t))).

Definition dropFrom (s : ModData) (l : list TermId) (t : TermId) (i : nat) : M (list TermId) :=
  let* r := filterM (fun x => notM (removable s t x)) (skipn (S i) l) in
  ret (firstn i l ++ r ++ [t]).

(** Add a reading unless an equal one is there; prefer readings without
    retract at the top, and smaller operations. *)
Definition addReading (s : ModData) (l : list TermId) (t : TermId) : M (list TermId) :=
  let* r := firstM (fun '(i, x) =>
    let* same := eqIn s t x in
    if (same : bool) then
      let* hx := headR x in
      let* ht := headR t in
      let* better := if (hx : bool) then ret (negb ht)
                     else if (ht : bool) then ret false else smaller_op s t x in
      if (better : bool) then fmap Some (dropFrom s l t i) else ret (Some l)
    else
      let* text := same_text x t in
      if (text : bool) then
        let* hx := headR x in
        let* ht := headR t in
        if hx && negb ht then fmap Some (dropFrom s l t i)
        else ret (if negb hx && ht then Some l else None)
      else ret None) (zipi l) in
  ret (odflt (l ++ [t]) r).
Definition addReadings (s : ModData) : list TermId -> list TermId -> M (list TermId) :=
  foldM (addReading s).

Fixpoint cart (l : list (list TermId)) : list (list TermId) :=
  match l with
  | [] => [[]]
  | l :: ls => let r := cart ls in flat_map (fun x => map (cons x) r) l
  end.

Section Parse.
  (** Evaluate a module expression (for [term.(MODULE)]); see [Syntax.v]. *)
  Variable modExprName : ModId -> string -> M MName.
  Variable p : Parser.
  Let s := p_s p.
  Let tok (i : nat) : string := arr_getd (p_tok p) i.
  Let par (i : nat) : Z := arr_getd (p_par p) i.

  (** Ways to match the rest of a production with the tokens [x ... y]; each
      says which segments belong to the arguments. *)
  Fixpoint tops (prod : list Tok) (x y : nat) : option (list (list (nat * nat * Srt))) :=
    match prod with
    | [] => if x <=? y then None else Some []
    | t :: rest =>
        if y <? x then None else
        match t with
        | TStr w => if String.eqb (trim w) (tok x) then tops rest (S x) y else None
        | TSort so =>
            Some (flat_map (fun i =>
              if Z.eqb (par x) (par i) then
                match tops rest (S i) y with
                | None => []
                | Some [] => [[(x, i, so)]]
                | Some l => map (cons (x, i, so)) l
                end
              else []) (range x (y + 1 - length rest)))
        end
    end.

  (** Build the terms with operation [o] from readings of the arguments. *)
  Definition joinArgs (o : Op) (cands : list (list TermId)) : M (list TermId) :=
    let* a := getAttr o in
    let skip : M (list TermId) := ret [] in
    let* l := mapM (fun ts =>
      let* ds := mapM getT ts in
      let* ok :=
        match a_gather a with
        | None => ret true
        | Some g =>
            allM (fun '(d, c) =>
              match t_head d with
              | HVar _ => ret true
              | HOp q =>
                  if negb (o_const q) && negb (t_paren d) then
                    let* b := getAttr q in
                    ret (negb ((String.eqb c "E" && (a_prio a <? a_prio b)%Z)
                               || (String.eqb c "e" && (a_prio a <=? a_prio b)%Z)))
                  else ret true
              end) (combine ds g)
        end in
      if negb ok then skip else
      let* t := tryOpt (mkT s o ts) in
      match t with
      | None => skip
      | Some t =>
          when (is_key o keyMetaIf && String.eqb (a_info a) sysDefault) (
            let s1 := t_sort ds!!1 in
            let s2 := t_sort ds!!2 in
            when (is_sub s s1 s2) (modT t (set_t_sort s2)) ;;
            when (is_sub s s2 s1) (modT t (set_t_sort s1))) ;;
          (* drop readings that priorities would associate differently *)
          let other (d : TermData) (at_end : bool) : M bool :=
            match t_head d with
            | HVar _ => ret false
            | HOp q =>
                let* b := getAttr q in
                let holes := if at_end then ends_hole o && starts_hole q
                             else starts_hole o && ends_hole q in
                if (a_prio a <? a_prio b)%Z && holes && negb (t_paren d) then
                  let* ks := subsOf d in
                  succeeds (
                    if at_end then
                      let* x := mkT s o (set_nth (length ts - 1) ks!!0 ts) in
                      mkT s q (set_nth 0 x ks)
                    else
                      let* x := mkT s o (set_nth 0 (lastd ks) ts) in
                      mkT s q (set_nth (length ks - 1) x ks))
                else ret false
            end in
          let* bad := orM (other (lastd ds) true) (other ds!!0 false) in
          ret (if (bad : bool) then [] else [t])
      end) (cart cands) in
    ret (List.concat l).

  (** Copies of the readings in a cell that could have the sort [so]. *)
  Definition selectCell (cell : list TermId) (so : Srt) : M (list TermId) :=
    let* l := mapM (fun t =>
      let* d := getT t in
      let* c := copyT (Some s) t in
      modT c (set_t_paren (t_paren d)) ;;
      let* cs := sortOf c in
      ret (if is_sub s cs so || is_sub s so cs || common_super s cs so || is_some (can_apply s so cs)
           then [c] else [])) cell in
    ret (List.concat l).

  (** Readings qualified by a sort or module: [term . NAME]. *)
  Definition qualified (dest cell : list TermId) (mn : MName) : M (list TermId) :=
    foldM (fun dest t =>
      let* d := getT t in
      match t_head d with
      | HVar _ => ret dest
      | HOp o =>
          let dest :=
            match nm_node mn with
            | Atom a _ =>
                match hd_error (sort_named s a) with
                | Some so => if is_sub s (o_res o) so then dest ++ [t] else dest
                | None => dest
                end
            | _ => dest
            end in
          let is_param := match atom_str mn with Some a => smem a (m_paraNames s) | None => false end in
          let om := o_mod o in
          let closed := negb (t_isComposite d) || t_paren d in
          let* direct := if is_some (o_modo o) && nm_eqb om mn
                         then notM (anyM (fun x => eqT x t) dest) else ret false in
          if (direct : bool) then ret (dest ++ [t])
          else if is_param && is_annot om && oeqb String.eqb (atom_str om) (atom_str mn) then
            if closed then addReading s dest t else ret dest
          else if is_param && is_atom om && is_initial (o_res o) then
            match find_index (fun n => oeqb String.eqb (Some n) (atom_str mn)) (m_paraNames s) with
            | Some i =>
                let* pm := getMod (m_paraMods s)!!i in
                if has_sort pm (o_res o) && closed then addReading s dest t else ret dest
            | None => ret dest
            end
          else
            let l := fold_left (fun l x =>
              if nm_eqb (o_mod x) mn && op_less s o x && negb (existsb (fun y => op_less s y x) l)
              then l ++ [x] else l) (ops_named s (o_name o)) [] in
            let* r := mapM (fun x => fmap olist (tryOpt (mkShared (Some s) x (t_subs d)))) l in
            ret (dest ++ List.concat r)
      end) dest cell.

  Definition numeric (t : string) : bool := is_some (parse_int t) || is_float t.

  (** The readings of the tokens [i ... e], from those of shorter segments. *)
  Definition readCell (seg : nat -> nat -> list TermId) (i e : nat) : M (list TermId) :=
    let len := e - i in
    let first := tok i in
    let last := tok e in
    let word := len =? 0 in
    let const (so : Srt) : M TermId :=
      let* o := newOp first [] so (Some (s_mod so)) in mk0 o [] in
    let has_nat := sys_sort_named s "NzNat" "NZNAT" in
    let has_int := sys_sort_named s "Int" "INT" in
    let has_float := sys_sort_named s "Float" "FLOAT" in
    let add_if (b : bool) (x : M TermId) (cell : list TermId) : M (list TermId) :=
      if b then let* t := x in addReading s cell t else ret cell in
    let maybe (x : M TermId) : M (list TermId) := fmap olist (tryOpt x) in
    let collect (f : TermId -> M (list TermId)) (l : list TermId) : M (list TermId) :=
      fmap (@List.concat _) (mapM f l) in
    let* cell :=
      match (if word then find (fun v => String.eqb (w_name v) first) (m_vars s) else None) with
      | Some v => let* t := tVar v in addReading s [] t
      | None => ret []
      end in
    let* cell :=
      if (1 <? len) && String.eqb first "(" && String.eqb last ")" then
        foldM (fun cell t => modT t (set_t_paren true) ;; addReading s cell t) cell (seg (S i) (e - 1))
      else ret cell in
    let* cell :=
      if negb word then ret cell else
      let* cell :=
        match parse_int first with
        | None => ret cell
        | Some k =>
            let* cell := add_if (has_nat && (0 <? k)%Z) (const (sort_in "NzNat" (atom "NZNAT"))) cell in
            add_if (has_int && (k <? 0)%Z) (const (sort_in "Int" (atom "INT"))) cell
        end in
      let* cell := add_if (has_float && is_float first) (const (sys_sort "Float" "FLOAT")) cell in
      if starts "'" first then
        foldM (fun cell so => let* t := const so in addReading s cell t) cell (odflt [] (m_qid s))
      else ret cell in
    let* cell := foldM (fun cell o =>
      match tops (o_prod o) i e with
      | None => ret cell
      | Some [] => add_if (o_const o) (mk0 o []) cell
      | Some ms =>
          foldM (fun cell m =>
            let* c := mapM (fun '(x, y, so) => selectCell (seg x y) so) m in
            let* ts := joinArgs o c in
            let* cell := addReadings s cell ts in
            if 1 <? length cell then
              let* l := checkRetract cell in
              match l with
              | [] => ret cell
              | [_] => ret l
              | _ => let* ll := checkPriority l in ret (if is_nil ll then l else ll)
              end
            else ret cell) cell ms
      end) cell (p_ops p) in
    let* cell :=
      if (1 <? len) && String.eqb (tok (e - 1)) "." then qualified cell (seg i (e - 2)) (atom last)
      else ret cell in
    let* cell :=
      if (3 <? len) && negb (String.eqb first "(") && String.eqb last ")" then
        (* [term . ( module expression )] *)
        let fix back (n pos cnt : nat) : option nat :=
          match n with
          | 0 => None
          | S n =>
              if pos <=? i then None else
              let pos := pos - 1 in
              let cnt := if String.eqb (tok pos) "(" then cnt - 1
                         else if String.eqb (tok pos) ")" then S cnt else cnt in
              if cnt =? 0 then Some pos else back n pos cnt
          end in
        match back (S e) e 1 with
        | None => ret cell
        | Some pos =>
            if (i + 2 <=? pos) && String.eqb (tok (pos - 1)) "." then
              let me := join " " (slice (S pos) e (p_toks p)) in
              let* mn := tryOpt (modExprName (p_id p) me) in
              match mn with
              | Some mn => qualified cell (seg i (pos - 2)) mn
              | None => ret cell
              end
            else ret cell
        end
      else ret cell in
    let* cell :=
      match (if (2 <? len) && starts "r:" first then cut (sdrop 2 first) ">" else None) with
      | None => ret cell
      | Some (sup, sub) =>
          match sort_named s (trim sup), sort_named s (trim sub) with
          | [a], [b] =>
              if is_sub_of (m_subs s) a b then
                let* l := collect (fun t =>
                  let* d := getT t in
                  if t_paren d && is_sub s (t_sort d) a then
                    maybe (
                      let* o := newOp (cat ["r:"; s_name a; ">"; s_name b; "(_)"]) [a] b (Some mBOBJ) in
                      modAttr o (set_a_info sysRetract) ;;
                      mkT s o [t])
                  else ret []) (seg (S i) e) in
                ret (cell ++ l)
              else ret cell
          | _, _ => ret cell
          end
      end in
    let call := String.eqb (tok (S i)) "(" && String.eqb last ")" in
    let* cell :=
      if (4 <? len) && String.eqb first "~setsort~" && call && String.eqb (tok (i + 3)) "," then
        let* l := mapM (fun so => collect (fun t => maybe (
          let* n := newOp (s_name so) [] univSort (Some mBOBJ) in
          let* c := mk0 n [] in
          let* o := setsortOp in
          mkT s o [c; t])) (seg (i + 4) (e - 1))) (sort_named s (tok (i + 2))) in
        ret (cell ++ List.concat l)
      else ret cell in
    if (2 <? len) && (String.eqb first "~sort~" || String.eqb first "~sort*~") && call
       && has_sys_sort s idSort then
      let* l := collect (fun t => maybe (
        let* o := if String.eqb first "~sort~" then sortOp else finalSortOp in
        mkT s o [t])) (seg (i + 2) (e - 1)) in
      ret (cell ++ l)
    else ret cell.

  (** All readings of the tokens. *)
  Definition runParser : M (list TermId) :=
    let n := length (p_toks p) in
    if n =? 0 then ret [] else
    let can_start (t : string) :=
      smem t (m_firsts s) || starts "'" t || starts "r:" t || starts "~setsort~" t
      || starts "~sort~" t || starts "~sort*~" t || numeric t in
    let can_end (len e : nat) :=
      let t := tok e in
      smem t (m_lasts s) || starts "'" t || ((0 <? len) && String.eqb (tok (e - 1)) ".") || numeric t in
    let firsts := arr_of_list (map can_start (p_toks p)) in
    let* tab := foldM (fun tab len =>
      foldM (fun tab i =>
        let e := i + len in
        if negb (Z.eqb (par i) (par e))
           || existsb (fun j => (par j <? par i)%Z) (range (S i) (S e))
           || negb (odflt false (arr_get firsts i)) || negb (can_end len e) then ret tab
        else
          let* cell := readCell (fun a b => arr_getd tab (a * n + b)) i e in
          ret (arr_set tab (i * n + e) cell)) tab (seq 0 (n - len)))
      (arr_of_list (repeat [] (n * n))) (seq 0 n) in
    ret (arr_getd tab (n - 1)).

  Definition unknown_toks : string :=
    join ", " (filter (fun t => negb (smem t (m_tokens s)) && negb (smem t [","; "("; ")"])) (p_toks p)).
End Parse.

Definition ambiguous {A} (s : ModData) (l : list TermId) : M A :=
  let line := "------------------------------------------" in
  let* a := structT s l!!0 false in
  let* b := structT s l!!1 false in
  let* (a, b) :=
    if String.eqb a b then
      let* a := structT s l!!0 true in let* b := structT s l!!1 true in ret (a, b)
    else ret (a, b) in
  throw (mkErr ETerm
    (cat ["multiple parsing results:"; nl; line; nl; a; line; nl; b; line]) (length l)).

Definition choose (s : ModData) (l : list TermId) : M TermId :=
  let* l := checkPriority l in
  let pick (r : M (list TermId)) (next : M TermId) : M TermId :=
    let* r := r in match r with [t] => ret t | _ => next end in
  pick (ret l) (pick (checkRetract l) (pick (filterM (hasOpT keyMetaIf) l)
    (pick (checkOverloading s l) (ambiguous s l)))).

Section Entry.
  Variable modExprName : ModId -> string -> M MName.

  Definition parseTerm (m : ModId) (st : string) : M TermId :=
    let* p := newParser m st in
    let* l := runParser modExprName p in
    match l with
    | [] =>
        let u := unknown_toks p in
        fail ETerm (format (
          if sempty u then "No parse for " ^^ trim st
          else cat ["Errors at the following token(s): "; u; ", when parsing """; trim st; """ "]))
    | [t] => ret t
    | _ => choose (p_s p) l
    end.

  (** Parse a term whose sort has to be related to [want]. *)
  Definition parseTermAs (m : ModId) (st : string) (want : Srt) : M TermId :=
    let* p := newParser m st in
    let s := p_s p in
    let* all := runParser modExprName p in
    let* l := filterM (fun t =>
      let* x := sortOf t in
      ret (less_sort s x want || less_sort s want x || common_sub s want x || common_super s want x)) all in
    match l with
    | [] =>
        if length all =? 1 then fail ETerm (cat [st; "is not on the sort "; s_name want]) else
        let u := unknown_toks p in
        fail ETerm (format (
          if sempty u then cat ["No parse for "; trim st; " "]
          else cat ["Errors at the following token(s): """; u; """, when parsing """; trim st; """ "]))
    | [t] => ret t
    | _ => choose s l
    end.
End Entry.
