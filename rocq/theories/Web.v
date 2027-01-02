(** Entry points for the browser version: the page hands over a document and
    asks for the result of one module, view or command at a time.

    The state after every item is kept, so that after an edit only the items
    from the first changed character onward are carried out again.  A state
    is a value that never changes, so keeping it costs nothing. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util Names State Signature Term Engine Module Builtin Lexer Syntax Commands.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** * JSON *)

Inductive J := JS (s : string) | JN (n : nat) | JB (b : bool) | JA (l : list J) | JO (l : list (string * J)).

Definition hex (n : nat) : string :=
  String (ascii_of_nat (if n <? 10 then 48 + n else 87 + n)) "".

(** The pieces of a text with the special characters replaced, last first;
    [from] is the begin of the part that was not put out yet. *)
Fixpoint esc_go (k : nat) (s : string) (from i : nat) (acc : list string) : list string :=
  match k with
  | 0 => String.substring from (i - from) s :: acc
  | S k =>
      match String.get i s with
      | None => String.substring from (i - from) s :: acc
      | Some c =>
          let n := code c in
          if (32 <=? n) && negb (n =? 34) && negb (n =? 92) then esc_go k s from (S i) acc else
          let e :=
            if (n =? 34) || (n =? 92) then String (ascii_of_nat 92) (String c "")
            else if n =? 10 then "\n" else if n =? 13 then "\r" else if n =? 9 then "\t"
            else cat ["\u00"; hex (Nat.div2 (Nat.div2 (Nat.div2 (Nat.div2 n)))); hex (Nat.modulo n 16)] in
          esc_go k s (S i) (S i) (e :: String.substring from (i - from) s :: acc)
      end
  end.
Definition quoted (s : string) : string :=
  let q := String (ascii_of_nat 34) "" in
  cat [q; cat (rev (esc_go (blen s) s 0 0 [])); q].

Fixpoint render (j : J) : string :=
  match j with
  | JS s => quoted s
  | JN n => show_nat n
  | JB b => if b then "true" else "false"
  | JA l => cat ["["; join "," (map render l); "]"]
  | JO l => cat ["{"; join "," (map (fun '(k, v) => cat [quoted k; ":"; render v]) l); "}"]
  end.

(** * What the page shows *)

Definition strs (l : list string) : J := JA (map JS l).

(** [B] and what it stands for, in [pr B is G[...]]. *)
Definition splitAlias (n : MName) : string * MName :=
  match nm_node n with Atom a (x :: _) => (a, x) | _ => ("", n) end.

Definition attrStr (o : Op) : M string :=
  let* a := getAttr o in
  ret (join " " (concat [
    if a_assoc a then ["assoc"] else [];
    if a_comm a then ["comm"] else [];
    if a_idem a then ["idem"] else [];
    match a_id a with Some i => ["id: " ^^ o_name i] | None => [] end;
    match a_strategy a with Some g => [cat ["strat ("; join " " (map show_Z g); ")"]] | None => [] end;
    if a_behavioral a then [] else ["ncong"]])).

Definition eqJ (e : Equation) : M J :=
  let* t := eqnStr e in
  ret (JO [("t", JS (clip 3000 t)); ("h", JS (e_home e)); ("l", JN (e_line e))]).

Definition nameJ (x : MName) : J :=
  let '(a, b) := splitAlias x in JO [("a", JS a); ("n", JS (nm_str b))].
Definition own_eqn (e : Equation) : bool :=
  negb (String.eqb (e_info e) sysDefault || String.eqb (e_info e) sysIntro).
Definition mod_str (m : option MName) : string := match m with Some m => nm_str m | None => "" end.

Definition moduleJ (m : ModId) : M J :=
  let* s := getMod m in
  let* builtin := isBuiltIn m in
  let* ops := filterM (fun o => if (builtin : bool) then ret true else notM (is_sys_op o)) (m_ops s) in
  let eqs := filter (fun e => builtin || own_eqn e) (m_eqs s ++ m_geqs s) in
  let lv := odflt [] (m_levels s) in
  let fix groups (i k : nat) (l : list nat) : nat :=
    match l with x :: l => if x <=? i then groups i (S k) l else k | [] => k end in
  let* params := mapM (fun '(i, (n, p)) =>
    let* t := modName p in
    ret (JO [("n", JS n); ("t", JS (nm_str t)); ("g", JN (groups i 0 lv))]))
    (zipi (combine (m_paraNames s) (m_paraMods s))) in
  let* jops := mapM (fun o =>
    let* a := attrStr o in
    ret (JO [("n", JS (o_name o)); ("d", strs (map (sort_str s) (o_args o))); ("r", JS (sort_str s (o_res o)));
             ("a", JS a); ("m", JS (nm_str (o_mod o)))])) (firstn 150 ops) in
  let* jeqs := mapM eqJ (firstn 150 eqs) in
  let imports k := map (fun x => JA [JS k; nameJ x]) in
  ret (JO [("name", JS (nm_str (m_name s))); ("ty", JN (m_ty s)); ("params", JA params);
    ("imports", JA (imports "protecting" (m_protects s) ++ imports "extending" (m_extends s)
                    ++ imports "using" (m_uses s)));
    ("sorts", JA (map (fun x => JO [("n", JS (sort_str s x)); ("m", JS (nm_str (s_mod x))); ("h", JB (is_hidden x))])
                   (filter (fun x => builtin || negb (s_sys x)) (m_sorts s))));
    ("subsorts", strs (subsort_lines s));
    ("ops", JA jops); ("eqs", JA jeqs); ("neqs", JN (length eqs))]).

(** What a view sends elsewhere: triples of kind, from, to.  Whatever keeps
    its name is left out, unless [all]. *)
Definition mapsJ (v : ViewId) (all : bool) (given : nat * (nat * nat)) : M (list J) :=
  let* d := getView v in
  let '(gs, (go, gt)) := given in
  let row k a b g := JA [JS k; JS a; JS (clip 600 b); JB g] in
  let sorts := filter_map (fun '(i, (a, b)) =>
    if negb (s_sys a) && (all || negb (String.eqb (s_name a) (s_name b)))
    then Some (row "sort" (s_name a) (s_name b) (i <? gs)) else None) (zipi (v_sortMap d)) in
  let* ops := mapM (fun '(i, (a, b)) =>
    let* sys := is_sys_op a in
    ret (if negb sys && (all || negb (String.eqb (o_name a) (o_name b)))
         then [row "op" (o_name a) (o_name b) (i <? go)] else [])) (zipi (v_opMap d)) in
  let* terms := mapM (fun '(i, (a, b)) =>
    let* a := strT a in
    let* b := strT b in
    ret (if all || negb (String.eqb a b) then [row "op" a b (i <? gt)] else [])) (zipi (v_trans d)) in
  ret (sorts ++ concat ops ++ concat terms).
Definition none_given : nat * (nat * nat) := (0, (0, 0)).

Definition paramsJ (d : ModData) : M (list string) :=
  mapM (fun '(n, p) => let* t := modName p in ret (cat [n; " :: "; nm_str t]))
    (combine (m_paraNames d) (m_paraMods d)).

Definition viewJ (v : ViewId) (given : list (ViewId * (nat * (nat * nat)))) : M J :=
  let* d := getView v in
  let* params := match v_main d with Some p => let* p := getMod p in paramsJ p | None => ret [] end in
  let* from := modName (v_source d) in
  let* to := modName (v_target d) in
  let* maps := mapsJ v true (odflt none_given (lookupP Nat.eqb given v)) in
  ret (JO [("name", JS (v_name d)); ("from", JS (nm_str from)); ("to", JS (nm_str to));
           ("params", strs params); ("maps", JA maps)]).

(** A name such as [G[view to TERM[N] is op x to 0 . end]]: the module that
    is instantiated, and what the views in the brackets change. *)
Definition specJ (n : MName) : M J :=
  match nm_node n with
  | Inst main args =>
      let* args := mapM (fun a =>
        match a with
        | AView name i src tgt =>
            let* maps := mapsJ i false none_given in
            ret (JO [("name", JS name); ("from", JS (nm_str src)); ("to", JS (nm_str tgt)); ("maps", JA maps)])
        | AMod m => ret (JO [("name", JS (nm_str m)); ("from", JS ""); ("to", JS (nm_str m)); ("maps", JA [])])
        end) args in
      ret (JO [("main", JS (match nm_node main with Annot a _ => a | _ => nm_str main end)); ("args", JA args)])
  | _ => ret (JO [("main", JS (nm_str n)); ("args", JA [])])
  end.

Definition instJ (i : RecInst) : M J :=
  let* g := getMod (i_generic i) in
  let* r := getMod (i_result i) in
  let* args := mapM (fun '(k, a) =>
    let* a := getMod a in
    let* maps := match m_view a with Some v => mapsJ v true none_given | None => ret [] end in
    let* vn := match m_view a with Some v => fmap v_name (getView v) | None => ret "" end in
    let* t := match nth_error (m_paraMods g) k with Some p => fmap nm_str (modName p) | None => ret "" end in
    ret (JO [("p", JS (odflt "" (nth_error (m_paraNames g) k))); ("t", JS t); ("m", JS (nm_str (m_name a)));
             ("v", JS vn); ("maps", JA maps)])) (zipi (i_args i)) in
  let* rest := paramsJ r in
  let* parts := mapM (fun '(n, (v, m)) =>
    let '(a, x) := splitAlias n in
    let* spec := specJ x in
    let* mn := modName m in
    let* maps := mapsJ v false none_given in
    ret (JO [("a", JS a); ("spec", spec); ("m", JS (nm_str mn)); ("maps", JA maps)])) (i_parts i) in
  let own := filter (fun e => (0 <? e_line e) && own_eqn e) (m_eqs r ++ m_geqs r) in
  let home := hd "" (split_char "[" (nm_str (m_name g))) in
  let mains := filter (fun e => String.eqb (e_home e) home) own in
  let* eqs := mapM eqJ (firstn 80 mains) in
  ret (JO [("depth", JN (i_depth i)); ("of", JS (nm_str (m_name g))); ("name", JS (nm_str (m_name r)));
           ("args", JA args); ("parts", JA parts); ("rest", strs rest); ("eqs", JA eqs);
           ("others", JN (length own - length mains))]).

Definition nodeJ (n : RecNode) : J :=
  JO [("d", JN (d_depth n)); ("k", JS (d_kind n)); ("t", JS (d_term n)); ("q", JS (d_text n));
      ("h", JS (match d_eqn n with Some e => e_home e | None => "" end));
      ("l", JN (match d_eqn n with Some e => e_line e | None => 0 end));
      ("s", JA (map (fun '(x, t) => JA [JS x; JS t]) (d_binds n)));
      ("i", JS (d_right n)); ("r", JS (d_result n)); ("w", JS (d_whole n))].

(** * Documents *)

(** Between two items, the session goes on reading at [p_pos]. *)
Record Snap := mkSnap {
  p_seen : nat;  (** how far the text was looked at *)
  p_state : State;
  p_pos : nat;
  p_char : nat;  (** the same position, counted in characters as the page does *)
  p_line : nat;
  p_json : string
}.

Record Web := mkWeb {
  w_base : option Snap;  (** the state before the document *)
  w_text : string;
  w_forget : bool;  (** results of later terms are never referred to in this document *)
  w_past : list Snap;  (** the items that the page has asked for, last first *)
  w_ahead : list Snap;  (** items from before the last change that are still valid *)
  w_done : bool
}.
Definition web0 : Web := mkWeb None "" false [] [] false.

(** Start.  Browsers give little stack, so reductions may nest only [depth]
    deep; a command may do [fuel] rewrites. *)
Definition webInit (h : Host) (gas depth fuel : nat) : string + Web :=
  let s := init_state h gas depth "." in
  let s := upd_s_st (set_x_fuel fuel) (upd_s_sess (set_n_files false) s) in
  match initBuiltins s with
  | Ok _ s => inr (mkWeb (Some (mkSnap 0 s 0 0 1 "")) "" false [] [] false)
  | Fail e _ => inl (er_msg e)
  end.

Fixpoint common (k : nat) (a b : string) (i : nat) : nat :=
  match k with
  | 0 => i
  | S k =>
      match String.get i a, String.get i b with
      | Some x, Some y => if Ascii.eqb x y then common k a b (S i) else i
      | _, _ => i
      end
  end.
Fixpoint take_while {A} (p : A -> bool) (l : list A) : list A :=
  match l with x :: l => if p x then x :: take_while p l else [] | [] => [] end.

(** Load a document; also gives how many leading items are still valid. *)
Definition webSource (src : string) (w : Web) : nat * Web :=
  let src := if ends nl src then src else src ^^ nl in
  let forget := negb (has_sub src "call-that" || has_sub src "apply") in
  let same := common (blen src) src (w_text w) 0 in
  let whole := (blen src =? blen (w_text w)) && (same =? blen src) in
  let keep :=
    if Bool.eqb forget (w_forget w)
    then take_while (fun k => whole || (p_seen k <? same)) (rev_append (w_past w) (w_ahead w)) else [] in
  (length keep, mkWeb (w_base w) src forget [] keep false).

(** Words that begin a command at the start of a line: reading goes on there
    after an error. *)
Definition starting : list string :=
  ["obj"; "th"; "bth"; "dth"; "view"; "make"; "open"; "openr"; "close"; "red"; "reduce"; "cred"; "show";
   "set"; "select"; "start"; "apply"; "parse"; "***>"; "theory"; "object"; "in"].
Fixpoint recover_go (k : nat) (b : string) (i : nat) : nat :=
  match k with
  | 0 => i
  | S k =>
      match String.get i b with
      | None => i
      | Some c =>
          if code c =? 10 then
            (* no word that begins a command is longer than eight letters *)
            let word := hd "" (split_by (fun c => is_sp c || ceqb c "[" || ceqb c "(")
                                 (String.substring (S i) 9 b)) in
            if smem word starting then S i else recover_go k b (S i)
          else recover_go k b (S i)
      end
  end.
Definition recover (b : string) (i : nat) : nat := recover_go (S (blen b) - i) b i.

Definition is_nl (c : ascii) : bool := code c =? 10.

(** Nothing, if it fails. *)
Definition optJ (k : string) (x : M J) (s : State) : list (string * J) :=
  match x s with Ok j _ => [(k, j)] | Fail _ _ => [] end.

(** One item: its first token, whether the text ended, whether it failed. *)
Definition item : M (Token * (bool * bool)) :=
  let* t := catch (fmap inl peek) (fun e => printErr e ;; fmap inr getSrc) in
  match t with
  | inr r => ret (set_k_kind Other (set_k_line (r_line r) (set_k_start (r_pos r) (set_k_stop (r_pos r) inh))), (false, true))
  | inl t =>
      if is_eof t || in_kw t ["q"; "quit"; "eof"] then ret (t, (true, false)) else
      catch (let* b := command batch in
             if (b : bool) then ret (t, (false, false)) else let* u := peek in syntaxErr u)
        (fun e =>
          match er_kind e, sempty (er_msg e) with
          | EQuit, false => putLn (er_msg e)
          | _, _ => printErr e
          end ;;
          ret (t, (false, true)))
  end.

Definition webItem (w : Web) (old : Snap) : option Snap :=
  let b := w_text w in
  let src := set_r_line (p_line old) (set_r_pos (p_pos old) (new_src b true false)) in
  let start (s : State) :=
    set_s_out [] (set_s_src src (set_s_rec (new_recorder true)
      (upd_s_st (fun x => set_x_rewrites 0 (set_x_depth 0 (set_x_turnoff2Eq false (set_x_turnoff3Eq false x)))) s))) in
  match item (start (p_state old)) with
  | Fail _ _ => None
  | Ok (_, (true, _)) _ => None
  | Ok (tok, (false, failed)) s =>
      let src := s_src s in
      let sess := s_sess s in
      let recd := s_rec s in
      let image := k_image tok in
      let stop := match (if r_cur src =? 0 then None else arr_get (r_toks src) (r_cur src - 1)) with
                  | Some t => k_stop t
                  | None => Nat.max (k_start tok) (p_pos old)
                  end in
      (* where the next item begins *)
      let next := if failed then recover b (Nat.max stop (S (k_start tok))) else stop in
      (* a line break counts when the character after it is read *)
      let line := count_from is_nl b (next - Nat.max 1 (p_pos old)) (p_pos old - 1) (p_line old) in
      let char i := count_from (fun c => negb (is_cont c)) b (i - p_pos old) (p_pos old) (p_char old) in
      let of_module m := match m with Some m => optJ "module" (moduleJ m) s | None => [] end in
      let extra :=
        if failed then [] else
        (if smem image ["obj"; "object"; "th"; "theory"; "bth"; "dth"; "make"] then of_module (n_cur sess) else [])
        ++ (if smem image ["open"; "openr"; "select"] then of_module (or_else (n_dyn sess) (n_cur sess)) else [])
        ++ (if String.eqb image "view" then
              match last_opt (n_views sess) with
              | Some (_, v) => optJ "view" (viewJ v (rev (c_given recd))) s
              | None => []
              end else [])
        ++ (if is_nil (c_insts recd) then [] else
              optJ "insts" (fmap JA (mapM instJ (rev (firstn 24 (c_insts recd))))) s) in
      let steps :=
        if (0 <? arr_size (c_nodes recd)) && smem image ["red"; "reduce"]
        then [("steps", JA (map nodeJ (arr_list (c_nodes recd)))); ("more", JB (c_full recd))] else [] in
      let log := if sempty (c_log recd) then [] else [("log", JS (clip (200 * 200) (c_log recd)))] in
      let json := render (JO ([("key", JS image); ("line", JN (k_line tok)); ("from", JN (char (k_start tok)));
        ("to", JN (char stop)); ("out", JS (clip (100 * 200) (cat (rev (s_out s))))); ("failed", JB failed);
        ("rewrites", JN (x_rewrites (s_st s)))] ++ extra ++ steps ++ log)) in
      let clean s := set_s_out [] (set_s_src (new_src "" true false) (set_s_rec (new_recorder false) s)) in
      (* the terms of a reduction are not needed any more, unless it made a module *)
      let state :=
        if smem image ["red"; "reduce"; "cred"; "parse"] && w_forget w
           && (arr_size (s_mods s) =? arr_size (s_mods (p_state old)))
        then set_s_sess (set_n_term None sess) (set_s_uid (s_uid s) (set_s_st (s_st s) (p_state old)))
        else clean s in
      Some (mkSnap (Nat.max (r_pos src) next) state next (char next) line json)
  end.

(** The result of the next item as JSON, or the empty text at the end. *)
Definition webStep (w : Web) : string * Web :=
  let 'mkWeb base text forget past ahead dn := w in
  match ahead with
  | k :: ahead => (p_json k, mkWeb base text forget (k :: past) ahead dn)
  | [] =>
      if dn then ("", w) else
      match (match past with k :: _ => webItem w k | [] => obind base (webItem w) end) with
      | Some k => (p_json k, mkWeb base text forget (k :: past) [] false)
      | None => ("", mkWeb base text forget past [] true)
      end
  end.
