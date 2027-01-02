(** The parser for commands and modules.

    As in the original, commands are executed while they are read.

    Module expressions contain terms (in views), and terms contain module
    expressions (in qualified names).  All of this recursion goes through
    one function, [modExpr], so the functions are written for a given
    [modExpr] and the knot is tied at the end. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util Names State Signature Term TermParser Module Builtin View Lexer.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** * Reading tokens *)

(** The [n]-th token after the current one, from 1. *)
Definition peekN (n : nat) : M Token := repeatM (fun _ : unit =>
  let* r := getSrc in
  let size := arr_size (r_toks r) in
  match arr_get (r_toks r) (r_cur r + n - 1) with
  | Some t => ret (Done t)
  | None =>
      let last := if size =? 0 then None else arr_get (r_toks r) (size - 1) in
      match last with
      | Some (mkToken Eof _ _ _ _ _ _ _ as t) => ret (Done t)
      | _ => let* t := lex in modSrc (upd_r_toks (fun a => arr_push a t)) ;; ret (Next tt)
      end
  end) tt.
Definition peek : M Token := peekN 1.

(** The token read last. *)
Definition lastTok : M Token :=
  let* r := getSrc in
  ret (if r_cur r =? 0 then inh else arr_getd (r_toks r) (r_cur r - 1)).

Definition tk_eqb (a b : TK) : bool :=
  match a, b with
  | Kw, Kw | Ident, Ident | Int, Int | Flt, Flt | Comment, Comment | Other, Other | Eof, Eof => true
  | _, _ => false
  end.
Definition is_kind (k : TK) (t : Token) : bool := tk_eqb (k_kind t) k.
Definition is_eof : Token -> bool := is_kind Eof.
Definition is_id : Token -> bool := is_kind Ident.
Definition id_or_int (t : Token) : bool := is_id t || is_kind Int t.
(** The token is the reserved word or symbol [s]. *)
Definition is_kw (t : Token) (s : string) : bool := is_kind Kw t && String.eqb (k_image t) s.
Definition in_kw (t : Token) (l : list string) : bool := is_kind Kw t && smem (k_image t) l.

Definition next : M Token :=
  let* t := peek in
  when (negb (is_eof t)) (modSrc (upd_r_cur S)) ;;
  ret t.
Definition skipTok : M unit := next ;; ret tt.

Definition err {A} (l : list string) : M A := fail EParse (cat l).
Definition at_line (t : Token) : string := cat [" at line "; show_nat (k_line t); "."].
Definition at_pos' (t : Token) : string :=
  cat [" at line "; show_nat (k_line t); ", column "; show_nat (k_col t)].
Definition at_pos (t : Token) : string := at_pos' t ^^ ".".
Definition at_end (t : Token) : string :=
  cat [" at line "; show_nat (k_line t); ", column "; show_nat (k_endCol t); "."].
Definition at_lc (t : Token) : string :=
  cat [" at line "; show_nat (k_line t); " column "; show_nat (k_col t)].

Definition syntaxErr {A} (t : Token) : M A :=
  err ["Encountered """; if is_eof t then "<EOF>" else k_image t; """"; at_pos t].

Definition isNext (s : string) : M bool := let* t := peek in ret (is_kw t s).
Definition accept (s : string) : M bool :=
  let* b := isNext s in when b skipTok ;; ret b.
Definition need_tok (p : Token -> bool) : M Token :=
  let* t := peek in if p t then next else syntaxErr t.
Definition expect (l : list string) : M Token := need_tok (fun t => in_kw t l).
Definition expect1 (s : string) : M unit := expect [s] ;; ret tt.
Definition ident : M Token := need_tok is_id.
Definition identOrInt : M Token := need_tok id_or_int.
Definition intLit : M (Token * nat) :=
  let* t := need_tok (is_kind Int) in
  ret (t, Z.to_nat (odflt 0%Z (parse_int (k_image t)))).

(** Read while [p] holds. *)
Definition tokensWhile (p : Token -> bool) : M (list Token) :=
  fmap (@rev Token) (repeatM (fun l =>
    let* t := peek in
    if p t && negb (is_eof t) then skipTok ;; ret (Next (t :: l)) else ret (Done l)) []).

(** Run [x]; add [suffix] to the message of an error. *)
Definition located {A} (x : M A) (suffix : M string) : M A :=
  catch x (fun e =>
    if is_fatal e then throw e else
    let* s := suffix in throw (mkErr EParse (er_msg e ^^ s) (er_count e))).
Definition lastly (f : Token -> string) : M string := fmap f lastTok.

(** * Session helpers *)

Definition sep_line : string := "==========================================".
Definition sep : M unit := putLn sep_line.
Definition inFile : M bool := fmap r_file getSrc.
(** Print the separator when reading a file. *)
Definition fsep : M unit := let* f := inFile in when f sep.
(** Declarations are echoed only for an open module, in a file. *)
Definition echo (x : M string) : M unit :=
  let* s := getS in
  let* f := inFile in
  when (is_some (n_dyn s) && f) (let* x := x in sep ;; putLn x).

Definition getPoolMods : M (list (MName * ModId)) := gets s_pool.
Definition poolFind (n : MName) : M (option ModId) := gets (fun s => lookupP nm_eqb (s_pool s) n).
Definition saveModule (m : ModId) : M unit :=
  let* n := modName m in
  modify (upd_s_pool (fun l => putP nm_eqb l n m)) ;;
  modS (set_n_last (Some m)).
Definition getEnv : M Env := let* b := getPoolMods in envOf b.
Definition paraFind (n : string) : M (option ModId) :=
  fmap (fun s => lookupP String.eqb (n_para s) n) getS.

Definition getProp (m : ModId) (k : string) : M (option string) :=
  fmap (fun s => lookupP String.eqb (m_props s) k) (getMod m).
Definition setProp (m : ModId) (k v : string) : M unit :=
  modMod m (upd_m_props (fun l => putP String.eqb l k v)).
Definition dropProp (m : ModId) (k : string) : M unit :=
  modMod m (upd_m_props (filter (fun p => negb (String.eqb (fst p) k)))).

(** Find a module by its name, also among the parameters. *)
Definition findModule (n : string) : M (option ModId) :=
  let* p := paraFind n in
  match p with
  | Some m => let* m := cloneMod m in setProp m "parameter" n ;; ret (Some m)
  | None =>
      let* p := poolFind (atom n) in
      match p with Some m => fmap Some (cloneMod m) | None => defaultModule n end
  end.

(** The annotated module when it is a parameter. *)
Definition annotateParam (m : ModId) : M ModId :=
  let* n := getProp m "notation" in
  match n with Some n => let* env := getEnv in annotateModule m n env | None => ret m end.

(** * Names of operations *)

Definition nameWords : list string :=
  ["obj"; "th"; "bth"; "dth"; "endo"; "endth"; "endb"; "endd"; "end"; "pr"; "protecting"; "ex";
   "extending"; "us"; "using"; "dsort"; "dsorts"; "subsort"; "subsorts"; "<"; "->"; "var"; "vars";
   "is"; "let"; "||"; "jbo"; "ht"; "weiv"; "endview"; "theory"; "sh"; "quit"; "object"; "define";
   "input"].
Definition opWords : list string := nameWords ++
  ["sort"; "sorts"; "make"; "parens"; "include"; "reduction"; "inc"; "including"; "reduce"; "time";
   "associative"; "commutative"; "idempotent"; "gathering"; "precedence"; "identity"].
Definition gluedWords : list string := ["apply"; "within"; "at"; "print"; "start"].
Definition moreWords : list string :=
  ["+"; "*"; "eq"; "q"; "eof"; "select"; "show"; "set"; "trace"; "on"; "off"; "full"; "from"; "of";
   "in"] ++ gluedWords.

(** The text of a word in a name, with the oddities of the original. *)
Definition word_text (t : Token) : string :=
  let x := k_image t in
  if smem x gluedWords then x else if String.eqb x "reduction" then "result " else x ^^ " ".
Definition op_word (t : Token) : string :=
  if String.eqb (k_image t) "object" then "quit " else word_text t.
Definition any_word (t : Token) : bool := in_kw t opWords || in_kw t moreWords.
Definition adjacent (a b : Token) : bool := (k_endLine a =? k_line b) && (S (k_endCol a) =? k_col b).
Definition nextGlued (t : Token) : M bool := fmap (fun p => adjacent p t) lastTok.
Definition in_parens (x : string) : string := cat ["( "; trim x; " ) "].

Fixpoint opName_ (n : nat) : M string :=
  match n with
  | 0 => out_of_gas
  | S n =>
      repeatM (fun '(r, first) =>
        let* t := peek in
        let* glued := nextGlued t in
        let tr := if (glued : bool) then trim r else r in
        let go r : M (Step (string * bool) string) :=
          skipTok ;;
          let* b := isNext "(" in
          let* n2 := if (b : bool) then peekN 2 else ret inh in
          (* (NAME) inside of a name *)
          if b && (id_or_int n2 || in_kw n2 ["["; "]"; ","] || any_word n2) then
            skipTok ;;
            let* x := opName_ n in
            expect1 ")" ;;
            ret (Next (r ^^ in_parens x, false))
          else ret (Next (r, false)) in
        if id_or_int t || is_kw t "," then go (tr ^^ k_image t ^^ " ")
        else if is_kw t "[" then
          let u := trim r in
          let alpha := match char_at u (blen u - 1) with Some c => is_alpha c | None => false end in
          go ((if (alpha : bool) then r else tr) ^^ "[ ")
        else if is_kw t "]" then go (tr ^^ "] ")
        else if any_word t then go (r ^^ op_word t)
        else if (first : bool) then syntaxErr t else ret (Done r)) ("", true)
  end.
Definition opName : M string := gassed opName_.

Definition inParens {A} (x : M A) : M A := let* r := x in expect1 ")" ;; ret r.
(** [NAME] or [(NAME)] *)
Definition maybeParens (x y : M string) : M string :=
  let* b := accept "(" in if (b : bool) then inParens x else y.

(** The name of an identity: stops at the next attribute. *)
Definition simpleOpName : M string :=
  let stop := ["strat"; "strategy"; "gather"; "gathering"; "]"; "prec"; "precedence"; "assoc";
    "associative"; "comm"; "commutative"; "idem"; "idempotent"; "ncong"; ")"] in
  repeatM (fun '(r, first) =>
    let* t := peek in
    let* glued := nextGlued t in
    let finish : M (Step (string * bool) string) := if (first : bool) then syntaxErr t else ret (Done r) in
    let go r : M (Step (string * bool) string) :=
      skipTok ;;
      let* b := accept "(" in
      if (b : bool) then let* x := inParens opName in ret (Next (r ^^ in_parens x, false))
      else ret (Next (r, false)) in
    if smem (k_image t) stop then finish
    else if is_id t || is_kw t "," then go ((if (glued : bool) then trim r else r) ^^ k_image t ^^ " ")
    else if is_kind Int t then go (r ^^ k_image t ^^ " ")
    else if in_kw t nameWords || in_kw t moreWords then go (r ^^ word_text t)
    else finish) ("", true).

(** The name of an operation in a renaming, which ends at a comma. *)
Definition opNameNoComma : M string :=
  repeatM (fun '(r, first) =>
    let* t := peek in
    let go r : M (Step (string * bool) string) := skipTok ;; ret (Next (r, false)) in
    if id_or_int t then go (r ^^ k_image t ^^ " ")
    else if is_kw t "[" then
      skipTok ;;
      let* x := fmap trim opName in
      let* b := isNext "]" in
      if (b : bool) then
        go (r ^^ (if starts "[" x && ends "]" x then cat ["["; x; "] "] else cat ["[ "; x; " ] "]))
      else let* t := peek in syntaxErr t
    else if in_kw t opWords || in_kw t ["+"; "*"; "q"] then go (r ^^ op_word t)
    else if (first : bool) then syntaxErr t else ret (Done r)) ("", true).

(** * Terms, collected as texts *)

Definition termWords : list string :=
  ["<"; "->"; "dth"; "end"; "op"; "is"; "var"; "vars"; "with"; "within"; "apply"; "print"; "inc";
   "including"; "reduction"; "reduce"; "sorts"; "sort"; "make"; "eq"; "in"; "q"; "let"; "eof";
   "select"; "show"; "set"; "trace"; "on"; "off"; "full"; "from"; "of"; "time"; "rules"; "||";
   "jbo"; "associative"; "commutative"; "idempotent"; "ht"; "weiv"; "endview"; "gathering";
   "precedence"; "theory"; "sh"; "quit"; "input"; "define"; "identity"; "object"; "for"; "+"; "*";
   ","; ":"; "["; "]"].
Definition is_term_tok (t : Token) : bool := id_or_int t || is_kind Flt t || in_kw t termWords.
Definition last_word (r : string) : string := trim (lastd (split_char " " (trim r))).

(** A run of tokens; words that are no tokens of the module are cut into tokens. *)
Definition termTokens (s : ModData) : M string :=
  let unknown (t : Token) : M unit := err ["Unknown token: "; k_image t; at_pos t] in
  let nat' := sys_sort_named s "Nat" "NAT" in
  let int := sys_sort_named s "Int" "INT" in
  let float := sys_sort_named s "Float" "FLOAT" in
  let has := has_token s in
  let in_mod_name x := contains_token x (m_name s) || existsb (contains_token x) (m_protects s) in
  repeatM (fun '(r, last) =>
    let* t := peek in
    if negb (is_term_tok t) then ret (Done r) else
    skipTok ;;
    let near := match last with Some p => adjacent p t | None => false end in
    let x := k_image t in
    let go r : M (Step (string * option Token) string) := ret (Next (r, Some t)) in
    let isw := String.eqb x in
    if is_id t then
      let y :=
        if has x then x else
        let is_num := match parse_int x with Some n => if (n <? 0)%Z then int else nat' | None => false end in
        if negb is_num && is_nil (sort_named s x) then odflt x (option_map trim (decompose s x)) else x in
      go (cat [r; y; " "])
    else if is_kind Int t then
      go (cat [if negb (has x) && negb (nat' || float) && near then trim_end r else r; x; " "])
    else if is_kind Flt t then
      when (negb (has x) && negb float) (unknown t) ;; go (cat [r; x; " "])
    else if isw "," || isw ":" then go (cat [r; x; " "])
    else if isw "[" then
      let w := last_word r in
      let known := (has w || in_mod_name w) && negb (has (w ^^ "[")) in
      let quoted := match last with
        | Some p => String.eqb (k_image p) "," || starts "'" (k_image p) | None => false end in
      go ((if near && negb (known || (quoted && negb (String.eqb w "[") && negb (sempty w)))
           then trim r else r) ^^ "[ ")
    else if isw "]" then
      let w := last_word r in
      let glue := if String.eqb w "]" || sempty w then negb (has w && negb (has (w ^^ "]")))
                  else has (w ^^ "]") in
      go ((if near && glue then trim r else r) ^^ "] ")
    else when (negb (has x)) (unknown t) ;; go (cat [r; x; " "])) ("", None).

Fixpoint termText_ (n : nat) (s : ModData) : M string :=
  match n with
  | 0 => out_of_gas
  | S n =>
      let* file := inFile in
      (* a period followed by a parenthesis does not end a term in a file *)
      let* r := repeatM (fun '(r, first) =>
        let go r : M (Step (list string * bool) (list string)) := ret (Next (r, false)) in
        let* t := peek in
        let* dot := if is_kw t "." && file then let* u := peekN 2 in ret (is_kw u "(") else ret false in
        if is_term_tok t then let* x := termTokens s in go (" " :: trim x :: r)
        else if is_kw t "(" then
          skipTok ;;
          let* mid := repeatM (fun '(mid, empty) =>
            let* u := peek in
            if is_kw u ")" && negb empty then ret (Done mid) else
            let* dot := if is_kw u "." && file then let* v := peekN 2 in ret (is_kw v "(") else ret false in
            if is_kw u "." && negb dot then
              skipTok ;;
              when (negb (has_token s ".")) (err ["Unknown token: "; k_image u; at_pos u]) ;;
              ret (Next (". " :: mid, false))
            else let* x := termText_ n s in ret (Next (x :: mid, false))) (["( "], true) in
          expect1 ")" ;;
          go (") " :: mid ++ r)
        else if (dot : bool) then skipTok ;; go (". " :: r)
        else if (first : bool) then syntaxErr t else ret (Done r)) ([], true) in
      ret (cat (rev r))
  end.
Definition termText (s : ModData) : M string := gassed (fun n => termText_ n s).
Definition termOf (m : ModId) : M string := let* s := getMod m in termText s.

(** * Module expressions *)

Definition modId : M string := fmap k_image identOrInt.
Definition starts_mod_expr (t : Token) : bool := id_or_int t || is_kw t "(".

(** Position after the parenthesis that closes the one at 1. *)
Definition afterParen : M (option nat) :=
  repeatM (fun '(i, depth) =>
    let* t := peekN i in
    if is_eof t || (201 <? i) then ret (Done None)
    else if is_kw t "(" then ret (Next (S i, S depth))
    else if is_kw t ")" then
      ret (if depth =? 1 then Done (Some (S i)) else Next (S i, depth - 1))
    else ret (Next (S i, depth))) (1, 0).

(** The module whose parameters count: the parameters of a view, or the module. *)
Definition paramOwner (main : ModId) : M ModId :=
  let* d := getMod main in
  match m_view d with
  | Some v => let* vd := getView v in ret (odflt main (v_main vd))
  | None => ret main
  end.

(** Replace the parameters that are given already in the module [m]. *)
Definition instParams (main m : ModId) (views : list ViewId) (named : bool)
    : M (ModId * list ViewData) :=
  let* ow := paramOwner main in
  let* od := getMod ow in
  foldM (fun '(m, used) '(i, v0) =>
    let n := (m_paraNames od)!!i in
    let* d0 := getView v0 in
    let* env := getEnv in
    let* v := addNotation v0 n None env in
    let* md := getMod m in
    if negb (named || has_annotation md n) then ret (m, used) else
    let* d := getView v in
    importModule m (v_target d) ;;
    let* m := imgModule v m in
    let* a := modName (v_source d) in
    let* b := if (named : bool) then ret (atom (v_name d0)) else modName (v_target d) in
    let* mn := modName m in
    let* m := changeModuleName m a b (ch a b mn) in
    ret (m, used ++ [d])) (m, []) (zipi views).

(** The parameter at a position. *)
Definition paramAt (main : ModId) (i : nat) : M ModId :=
  let* s := getMod main in
  match nth_error (m_paraMods s) i with
  | Some m => ret m
  | None => fail EMod (cat ["module "; nm_str (m_name s); " has no "; show_nat (S i); "-th parameter"])
  end.

(** Keep the most special of overloaded operations. *)
Definition mostSpecial (s : ModData) (l : list Op) : list Op :=
  fold_left (fun pool o =>
    let found := existsb (fun p => op_less s p o || op_less s o p) pool in
    let pool := map (fun p => if op_less s p o then o else p) pool in
    if found then pool else pool ++ [o]) l [].

Definition none_found (t : Token) (s : ModData) : string :=
  cat ["No sort with name "; k_image t; " was found in the module "; nm_str (m_name s)].
Definition many_found (k : nat) (t : Token) (s : ModData) : string :=
  cat [show_nat k; " sorts with name "; k_image t; " was found in the module "; nm_str (m_name s)].

Definition sortRef (m : ModId) : M Srt :=
  let* t := identOrInt in
  let* s := getMod m in
  let none {A} : M A := err [none_found t s; at_end t] in
  match cut (k_image t) "." with
  | Some (n, ref) =>
      let look mn := find (fun y => srt_eqb y (sort_in n mn)) (m_sorts s) in
      match look (atom ref) with
      | Some x => ret x
      | None =>
          let* p := paraFind ref in
          match p with
          | None => none
          | Some p =>
              let* pn := modName p in
              match look (annotate pn ref) with Some x => ret x | None => none end
          end
      end
  | None =>
      match sort_named s (k_image t) with
      | [x] => ret x
      | [] => none
      | l => err [many_found (length l) t s; at_end t]
      end
  end.

Definition put_ren (r : renaming) (x : (string * string) * (string * string)) : renaming :=
  let same y := String.eqb (fst (fst y)) (fst (fst x)) in
  match find_index same r with Some i => set_nth i x r | None => r ++ [x] end.

(** One renaming, with the pairs for the name of the module. *)
Definition renameElt (base : MName) (m : ModId) : M (ModId * renaming) :=
  let* s := getMod m in
  let* b := accept "sort" in
  if (b : bool) then
    let* a := sortRef m in
    expect1 "to" ;;
    let* t := ident in
    let b := mk_sort (k_image t) (m_name s) (s_kind a) noInfo in
    let key x := cat ["sort "; s_name x; "."; nm_key (s_mod x)] in
    let* m := changeSort m base a b in
    ret (m, [((key a, key b), (s_name a, s_name b))])
  else
  expect1 "op" ;;
  let nm := maybeParens opNameNoComma opNameNoComma in
  let* a := fmap trim nm in
  let ops := ops_named s a in
  let* u := lastTok in
  when (is_nil ops) (err ["op "; a; " is not found in the module "; nm_str (m_name s); " at line "; show_nat (k_line u)]) ;;
  expect1 "to" ;;
  let* b := nm in
  foldM (fun '(m, r) o =>
    let* n := renameOp o (o_name o) b in
    let* m := replaceOperation m base o n in
    ret (m, r ++ [((o_key o, o_key n), (o_name o, o_name n))])) (m, []) ops.

(** For the browser version: all that is in the view now was written down. *)
Definition noteGiven (v : ViewId) : M unit :=
  let* on := recording in
  when on (
    let* d := getView v in
    modRec (upd_c_given (cons (v, (length (v_sortMap d), (length (v_opMap d), length (v_trans d))))))).

Section ModExpr.
  Variable modExpr : option ModId -> M ModId.

  (** The name of the module that a text in a term stands for. *)
  Definition nameOf (m : ModId) (s : string) : M MName :=
    isolated (new_src s false false) new_session (let* m := modExpr (Some m) in modName m).
  Definition tryParse (m : ModId) (st : string) : M (option TermId) := tryOpt (parseTerm nameOf m st).

  (** Operations named [name] for the target of a view, or a term. *)
  Definition opOrTerm (target : ModId) (name : string) (like : option Op) : M (Op + TermId) :=
    let* t := getMod target in
    let mname := nm_str (m_name t) in
    let l := ops_named t (normalize_op name) in
    let* l :=
      if 1 <? length l then
        match like with
        | Some o =>
            let l := filter (fun x => list_eqb srt_eqb (o_args x) (o_args o) && srt_eqb (o_res x) (o_res o)) l in
            if length l =? 1 then ret l else err ["module "; mname; " has multiple operator "; name]
        | None => err ["module "; mname; " has no unique operator "; name; "."]
        end
      else ret l in
    match l with
    | o :: _ => ret (inl o)
    | [] =>
        let st := cat (map (fun w => (if has_token t w then w else odflt w (decompose t w)) ^^ " ") (tokenize name)) in
        let* x := tryParse target st in
        match x with
        | Some x => ret (inr x)
        | None =>
            if has_sub name "_" then err ["module "; mname; " has no operator "; name] else
            match clean_named t (trim name) with
            | [o] => ret (inl o)
            | _ => err ["module "; mname; " has no unique operator "; name]
            end
        end
    end.

  (** [op a to b .] in a view *)
  Definition viewOp (v : ViewId) (quals warn : bool) : M unit :=
    let* t1 := lastTok in
    let nm : M (string * option string) :=
      let* b := accept "(" in
      if (b : bool) then
        let* d := getView v in
        let* r := inParens (termOf (v_tmodule d)) in
        let* p := peek in
        if quals && is_id p then
          let* t := next in
          if starts "." (k_image t) then ret (r, Some (sdrop 1 (k_image t)))
          else err ["expect . "; at_lc t; "."]
        else ret (r, None)
      else let* r := opName in ret (r, None) in
    let* (n1, q1) := nm in
    expect1 "to" ;;
    let* t2 := lastTok in
    let* (n2, q2) := nm in
    expect1 "." ;;
    let* d := getView v in
    let* src := getMod (v_source d) in
    let* tgt := getMod (v_target d) in
    let n1' := trim n1 in
    let n2' := trim n2 in
    let only (l : list Op) (q : option string) :=
      match q with Some q => filter (fun o => is_atom_of (o_mod o) q) l | None => l end in
    let many {A} (n : string) (s : ModData) (t : Token) : M A :=
      err ["Multiple operations with the name "; n; " in the module "; nm_str (m_name s); at_lc t; "."] in
    let addOps a b := located (addOpMap v a b) (ret (at_line t1)) in
    match only (ops_named src n1') q1 with
    | _ :: _ :: _ => many n1 src t1
    | [a] =>
        let ops2 := only (ops_named tgt n2') q2 in
        let ops2 := if 1 <? length ops2 then mostSpecial tgt ops2 else ops2 in
        match ops2 with
        | _ :: _ :: _ => many n2 tgt t2
        | [b] =>
            when (warn && oeqb op_eqb (op_of d a) (Some b)) (
              sep ;;
              putLn (cat ["Warning: duplicate mapping from "; clean_name a; " to "; clean_name b; at_lc t2; "."])) ;;
            addOps a b
        | [] =>
            let* t := tryParse (v_tmodule d) n2 in
            match t with
            | Some t =>
                if negb (o_const a) then
                  err [n1'; " is not a constant in the module "; nm_str (m_name src); at_pos' t2]
                else let* x := mk0 a [] in addTrans v x t
            | None =>
                match clean_named tgt n2' with
                | [b] => addOps a b
                | _ => err ["Unresolvable tokens "; n2'; at_pos' t2]
                end
            end
        end
    | [] =>
        let* lhs := tryParse (v_smodule d) n1 in
        let* rhs := match lhs with Some _ => tryParse (v_tmodule d) n2 | None => ret None end in
        let single l : option Op := match l with [o] => Some o | _ => None end in
        let lop := match lhs with None => single (clean_named src n1') | Some _ => None end in
        (* the source module, as in the original *)
        let rop := match rhs with None => single (clean_named src n2') | Some _ => None end in
        let* ok := succeeds (
          match lhs, rhs, lop, rop with
          | Some l, Some r, _, _ => addTrans v l r
          | Some l, _, _, Some r => let* r := mk0 r [] in addTrans v l r
          | _, Some r, Some l, _ => let* l := mk0 l [] in addTrans v l r
          | _, _, Some l, Some r => addOpMap v l r
          | _, _, _, _ => fail EView ""
          end) in
        if (ok : bool) then ret tt else
        let no (n : string) (s : ModData) (t : Token) : M unit :=
          err ["No operations with the name """; trim n; """ in the module "; nm_str (m_name s); at_lc t; "."] in
        when (is_none lhs) (no n1 src t1) ;;
        when (is_none rhs) (no n2 tgt t2) ;;
        err ["No parse "; at_lc t1; "."]
    end.

  (** The declarations of a view. *)
  Definition viewBody (v : ViewId) (local : bool) : M unit := repeatM (fun _ : unit =>
    let again : M (Step unit unit) := ret (Next tt) in
    let* d := getView v in
    let* b := orM (accept "var") (accept "vars") in
    if (b : bool) then
      let* n := ident in
      let* names := tokensWhile is_id in
      expect1 ":" ;;
      let* so := sortRef (v_source d) in
      expect1 "." ;;
      iterM (fun n => located (let* x := newVar (k_image n) so in addViewVar v x) (ret (at_pos n))) (n :: names) ;;
      again
    else
    let* b := accept "sort" in
    if (b : bool) then
      let* t := lastTok in
      let* a := sortRef (v_source d) in
      expect1 "to" ;;
      let* b := sortRef (v_target d) in
      expect1 "." ;;
      when (negb local && oeqb srt_eqb (sort_of d a) (Some b)) (
        sep ;;
        putLn (cat ["Warning: duplicate mapping from "; s_name a; " to "; s_name b; " at line "; show_nat (k_line t)])) ;;
      located (addSortMap v a b) (ret (at_line t)) ;;
      again
    else
    let* b := accept "op" in
    if (b : bool) then viewOp v local (negb local) ;; again else ret (Done tt)) tt.

  Definition localView (md : option ModId) (source : ModId) : M ModId :=
    expect1 "view" ;;
    expect1 "to" ;;
    let* target := modExpr md in
    expect1 "is" ;;
    let* v := newView "" source target in
    viewBody v true ;;
    noteGiven v ;;
    let* t := expect ["end"; "endv"; "weiv"; "endview"] in
    located (validate v) (ret (at_pos t)) ;;
    setView target v ;;
    ret target.

  Definition modRef (md : option ModId) (name : string) : M ModId :=
    let* p := match md with Some _ => paraFind name | None => ret None end in
    match p with
    | Some p =>
        setProp p "notation" name ;;
        let* m := cloneMod p in
        setProp m "parameter" name ;;
        ret m
    | None =>
    let* p := poolFind (atom name) in
    match p with
    | Some m => cloneMod m
    | None =>
    let* p := defaultModule name in
    match p with
    | Some m => ret m
    | None =>
    let* s := getS in
    match lookupP String.eqb (n_views s) name with
    | Some v =>
        let* d := getView v in
        let* m := cloneMod (v_target d) in
        setView m v ;;
        ret m
    | None =>
    let* l := match md with
              | Some md => let* d := getMod md in ret (sort_named d name)
              | None => ret [] end in
    match l with
    | [so] =>
        let* m := newMod (if is_initial so then 0 else if is_hidden so then 2 else 1) (atom name) in
        let* b := createBool in
        protectedImport m b ;;
        addSort m so ;;
        ret m
    | _ => let* t := lastTok in err ["Unknown module: "; name; at_end t]
    end end end end end.

  (** One argument of [instantiate]. *)
  Definition Args := (list ModId * list (option string) * list ViewId)%type.

  (** [(OP).MODULE] or [(OP).(MODULE EXPRESSION)] *)
  Definition opArg (md : option ModId) (main : ModId) (dotted : bool) (views : list ViewId)
      : M (ModId * ViewId) :=
    let i := length views in
    skipTok ;;
    let* name :=
      if dotted then inParens opName else
      repeatM (fun name =>
        let* u := next in
        if is_kw u ")" then ret (Done name) else
        let pre := if sempty name then "" else name ^^ " " in
        if is_kw u "(" then
          let* x := inParens opName in ret (Next (cat [pre; " ( "; x; " ) "]))
        else ret (Next (pre ^^ k_image u))) "" in
    let* u := next in
    let* (target, ref) :=
      if dotted then
        expect1 "(" ;;
        let* x := inParens (modExpr md) in
        let* n := modName x in
        ret (x, cat ["("; nm_str n; ")"])
      else
        let ref := sdrop 1 (k_image u) in
        let* x := findModule ref in
        match x with
        | Some x => ret (x, ref)
        | None => err ["No module has the name "; ref; at_pos u]
        end in
    located (
      let* ow := paramOwner main in
      let* source := paramAt ow i in
      let* s := getMod source in
      match filter (fun o => nm_eqb (o_mod o) (m_name s)) (m_ops s) with
      | [o] =>
          let* par := isParameterized source in
          let* (source, o) :=
            if (par : bool) then ret (source, o) else
            let* (x, used) := instParams main source views false in
            let* o := foldM (fun o d =>
              let* o := imgOp d o in
              let* a := modName (v_source d) in
              let* b := modName (v_target d) in
              op_ch a b o) o used in
            ret (x, o) in
          let* what := opOrTerm target name (if i =? 0 then None else Some o) in
          let plain := cat ["("; trim name; ")."; ref] in
          let* vname :=
            match what with
            | inr t => if o_const o then let* x := strT t in ret (cat ["("; x; ")."; ref]) else ret plain
            | inl _ => ret plain
            end in
          let* v := newView vname source target in
          match what with
          | inl b => addOpMap v o b
          | inr t =>
              when (negb (o_const o)) (fail EView (name ^^ " is not a constant")) ;;
              let* x := mk0 o [] in addTrans v x t
          end ;;
          validate v ;;
          setView target v ;;
          ret (target, v)
      | _ => fail EView (cat ["module "; nm_str (m_name s); " doesn't have a single operator"])
      end) (ret (" " ^^ at_pos' u)).

  (** A module expression as an argument, with the view that it stands for. *)
  Definition modArg (md : option ModId) (main : ModId) (views : list ViewId)
      : M (ModId * option string * ViewId) :=
    let i := length views in
    let* x := modExpr md in
    let* flag := getProp x "parameter" in
    when (is_some flag) (dropProp x "parameter") ;;
    let* u := lastTok in
    let* v := located (
      let* ow := paramOwner main in
      let* p := paramAt ow i in
      let* par := isParameterized p in
      let* p := if (0 <? i) && negb par then fmap fst (instParams main p views false) else ret p in
      let* xd := getMod x in
      let* pn := modName p in
      let* v :=
        match m_view xd with
        | Some v =>
            let* d := getView v in
            let* sn := modName (v_source d) in
            if (i =? 0) && negb (nm_eqb sn pn) then
              fail EMod (cat ["the view is defined on "; nm_str sn; ", not on "; nm_str pn])
            else ret v
        | None =>
            let* v := viewFor x p in
            match v with
            | Some v => setView x v ;; ret v
            | None => fail EMod (cat [nm_str (m_name xd); " is not an instance of "; nm_str pn])
            end
        end in
      if i =? 0 then
        let* od := getMod ow in
        let* env := getEnv in
        let* v := addNotation v (m_paraNames od)!!i None env in
        validate v ;;
        ret v
      else ret v) (ret (" " ^^ at_pos' u)) in
    ret (x, flag, v).

  (** The arguments of a parameterized module, after [[]. *)
  Definition instantiate (md : option ModId) (m : ModId) : M ModId :=
    let* start := lastTok in
    let* main := let* c := cloneMod m in annotateParam c in
    let* (p, _) := repeatM (fun '(mods, flags, views) =>
      let* t := peek in
      let* close := if is_kw t "(" then afterParen else ret None in
      let* (qualified, dotted) :=
        match close with
        | None => ret (false, false)
        | Some n =>
            let* u := peekN n in
            let* w := if is_kw u "." then peekN (S n) else ret inh in
            ret (is_id u && starts "." (k_image u), is_kw u "." && is_kw w "(")
        end in
      let* (p, v) :=
        if qualified || dotted then
          let* (x, v) := opArg md main dotted views in ret (x, None, v)
        else if is_kw t "view" then
          let* source := located (
            let* p := paramAt main (length views) in
            let* par := isParameterized p in
            fmap fst (instParams main p views par)) (lastly at_end) in
          let* x := localView md source in
          let* xd := getMod x in
          ret (x, None, odflt 0 (m_view xd))
        else modArg md main views in
      let acc := (mods ++ [fst p], flags ++ [snd p], views ++ [v]) in
      let* more := accept "," in
      ret (if (more : bool) then Next acc else Done acc)) ([], [], []) in
    let '(mods, flags) := p in
    expect1 "]" ;;
    located (
      let* d := getMod main in
      let* env := getEnv in
      let* inner := match m_view d with
                    | Some v => let* vd := getView v in ret (is_some (v_main vd))
                    | None => ret false end in
      match m_view d, inner with
      | Some v, true =>
          let* v := instanceView v mods flags env in
          let* vd := getView v in
          setView (v_target vd) v ;;
          ret (v_target vd)
      | _, _ => instanceBy main mods flags env
      end) (ret (at_end start)).

  Definition modTerm (md : option ModId) : M ModId :=
    let* b := accept "(" in
    let* m := if (b : bool) then inParens (modExpr md) else let* n := modId in modRef md n in
    repeatM (fun m =>
      let* b := accept "*" in
      if (b : bool) then
        expect1 "(" ;;
        let* base := modName m in
        let* (m, r) := repeatM (fun '(m, r) =>
          let* (m, l) := renameElt base m in
          let r := fold_left put_ren l r in
          let* more := accept "," in
          ret (if (more : bool) then Next (m, r) else Done (m, r))) (m, []) in
        expect1 ")" ;;
        let* old := modName m in
        let new := nm_ren old r in
        let* m := changeModuleName m old new new in
        ret (Next m)
      else
      let* b := accept "[" in
      if (b : bool) then let* m := instantiate md m in ret (Next m) else ret (Done m)) m.

  Definition modExprBody (md : option ModId) : M ModId :=
    let* m1 := modTerm md in
    let* m1 := annotateParam m1 in
    let* t := peek in
    when (is_kw t "||") (err ["products of modules are not supported"; at_line t]) ;;
    let* m1 := annotateParam m1 in
    let* b := accept "+" in
    if (b : bool) then
      let* m2 := modExpr md in
      let* m2 := annotateParam m2 in
      let* a := getMod m1 in
      let* b := getMod m2 in
      let* m := newMod (Nat.max (m_ty a) (m_ty b)) (nm_sum (m_name a) (m_name b)) in
      located (protectedImport m m1 ;; protectedImport m m2) (lastly at_line) ;;
      ret m
    else ret m1.
End ModExpr.

Fixpoint modExpr_ (n : nat) (md : option ModId) : M ModId :=
  match n with
  | 0 => out_of_gas
  | S n => modExprBody (modExpr_ n) md
  end.
Definition modExpr (md : option ModId) : M ModId := gassed (fun n => modExpr_ n md).

Definition parseIn : ModId -> string -> M TermId := parseTerm (nameOf modExpr).
Definition parseInAs : ModId -> string -> Srt -> M TermId := parseTermAs (nameOf modExpr).

(** The parameters [X Y :: M, Z :: N] up to [\]]. *)
Definition parameters (m : ModId) : M unit :=
  repeatM (fun _ : unit =>
    let* names := tokensWhile id_or_int in
    expect1 "::" ;;
    let* p := modExpr (Some m) in
    iterM (fun t =>
      located (let* env := getEnv in addParameter m (k_image t) p env) (ret (at_end t)) ;;
      modS (upd_n_para (fun l => putP String.eqb l (k_image t) p))) names ;;
    let* more := accept "," in
    ret (if (more : bool) then Next tt else Done tt)) tt ;;
  expect1 "]".

Definition viewDecl : M ViewId :=
  let* t := identOrInt in
  let* b := accept "[" in
  let* pm :=
    if (b : bool) then
      let* m := newMod 1 (atom ("parameter-module-in-view" ^^ k_image t)) in
      parameters m ;; ret (Some m)
    else ret None in
  expect1 "from" ;;
  let* source := modExpr pm in
  expect1 "to" ;;
  let* target := modExpr pm in
  let* b := accept "with" in
  let* (target, views) :=
    if negb b then ret (target, None) else
    expect1 "[" ;;
    let* sd := getMod source in
    let* td := getMod target in
    let* (mods, vs) := repeatM (fun '(mods, vs) =>
      let i := length mods in
      let* u := lastTok in
      let here := ret (at_lc u) in
      let* p := located (paramAt target i) here in
      let* x := localView modExpr pm p in
      let* xd := getMod x in
      let v := odflt 0 (m_view xd) in
      let* w := renameView v "" in
      let* v := located (
        match nth_error (m_paraNames sd) i with
        | None => fail EMod (cat ["module "; nm_str (m_name sd); " has no "; show_nat (S i); "-th parameter"])
        | Some a => let* env := getEnv in addNotation v a (nth_error (m_paraNames td) i) env
        end) here in
      let* vd := getView v in
      setView (v_target vd) v ;;
      let acc := (mods ++ [v_target vd], vs ++ [w]) in
      let* more := accept "," in
      ret (if (more : bool) then Next acc else Done acc)) ([], []) in
    expect1 "]" ;;
    let* new := located (let* env := getEnv in instanceBy target mods (map (fun _ => None) mods) env)
      (lastly at_lc) in
    modMod new (fun s =>
      set_m_name (m_name td) (upd_m_paraNames (fun l => l ++ m_paraNames sd)
        (upd_m_paraMods (fun l => l ++ m_paraMods sd)
          (set_m_levels (Some [length (m_paraNames sd)]) s)))) ;;
    ret (new, Some vs) in
  expect1 "is" ;;
  let* v := newView (k_image t) source target in
  when (is_some pm) (modView v (set_v_main pm)) ;;
  viewBody modExpr v false ;;
  noteGiven v ;;
  located (
    match views with
    | Some l => modView v (set_v_views l) ;; recordView v
    | None => ret tt
    end ;;
    validate v) (lastly at_pos) ;;
  ret v.

(** * Declarations *)

(** Copy of [m] under the name [n], as in [pr n is m]. *)
Definition aliasModule (m : ModId) (n : string) : M ModId :=
  let* k := getProp m "notation" in
  let* m := match k with
            | Some k => let* old := modName m in
                        changeModuleName m old (annotate old k) (annotate old k)
            | None => ret m end in
  let* old := modName m in
  let new := atom_of n [old] in
  changeModuleName m old new new.

Definition importDecl (m : ModId) (kind : string) : M unit :=
  let isw := String.eqb kind in
  let* t := peek in
  let* u := if is_id t then peekN 2 else ret inh in
  (if is_id t && is_kw u "is" then
    skipTok ;; skipTok ;;
    let* x := modExpr (Some m) in
    located (
      echo (let* n := modName x in
            ret (cat [if isw "protecting" then kind else "using"; " "; k_image t; " is "; nm_str n])) ;;
      let* x := aliasModule x (k_image t) in
      protectedImport m x ;;
      saveModule x) (lastly at_line)
  else
    repeatM (fun _ : unit =>
      let* t := peek in
      if negb (starts_mod_expr t) then ret (Done tt) else
      let* x := modExpr (Some m) in
      located (
        let* x := annotateParam x in
        (if isw "protecting" then protectedImport m x
         else if isw "extending" then extendedImport m x else usedImport m x) ;;
        echo (let* n := modName x in ret (cat [kind; " "; nm_str n]))) (lastly at_line) ;;
      ret (Next tt)) tt ;;
    when (isw "including") (
      let* b := accept "with" in when b (tokensWhile is_id ;; ret tt))) ;;
  expect1 ".".

Definition sortsDecl (m : ModId) : M unit :=
  let* s := getMod m in
  let* l := tokensWhile id_or_int in
  iterM (fun t =>
    let so := mk_sort (k_image t) (m_name s)
      (if m_ty s =? 2 then Hidden else if m_ty s =? 0 then Initial else Plain) noInfo in
    addSort m so ;;
    attempt (addSubsort m univSort so)) l ;;
  expect1 ".".

(** At least one sort. *)
Definition sortRefs (m : ModId) : M (list Srt) :=
  repeatM (fun l =>
    let* s := sortRef m in
    let* t := peek in
    ret (if id_or_int t then Next (l ++ [s]) else Done (l ++ [s]))) [].

Definition subsortDecl (m : ModId) : M unit :=
  let* t := lastTok in
  let* small := sortRefs m in
  repeatM (fun small =>
    expect1 "<" ;;
    let* big := sortRefs m in
    located (iterM (fun a => iterM (fun b => addSubsort m b a) big) small) (ret (at_line t)) ;;
    let* more := isNext "<" in
    ret (if (more : bool) then Next big else Done tt)) small ;;
  expect1 ".".

Definition varDecl (m : ModId) : M unit :=
  let* names := tokensWhile (fun t => is_id t || is_kw t "q") in
  when (is_nil names) (let* t := peek in syntaxErr t) ;;
  expect1 ":" ;;
  let* so := sortRef m in
  expect1 "." ;;
  iterM (fun t => located (let* v := newVar (k_image t) so in addVar m v) (ret (at_pos t))) names ;;
  echo (ret (cat [if 1 <? length names then "vars " else "var "; join " " (map k_image names); " : "; s_name so])).

Definition varImport (m : ModId) : M unit :=
  let* t := lastTok in
  let* p := peek in
  let* name := if id_or_int p then fmap Some modId else ret None in
  expect1 "." ;;
  echo (ret (match name with Some n => "vars-of " ^^ n | None => "vars-of" end)) ;;
  let* from := match name with
               | Some n => poolFind (atom n)
               | None => let* s := getS in ret (or_else (n_dyn s) (n_last s)) end in
  match from with
  | None => err ["no module "; odflt "null" name; " is found"; at_pos t]
  | Some x => located (let* d := getMod x in iterM (addVar m) (m_vars d)) (ret (at_pos t))
  end.

(** One attribute of an operation declaration. *)
Definition opProperty (ops : list Op) (m : ModId) : M unit :=
  let* s := getMod m in
  let* t := next in
  let each (f : Op -> M unit) : M unit := located (iterM f ops) (lastly at_pos) in
  if is_kw t "ncong" then each (fun o => modAttr o (set_a_behavioral false))
  else if in_kw t ["assoc"; "associative"] then each (setAssocS s)
  else if in_kw t ["comm"; "commutative"] then each (setCommS s)
  else if in_kw t ["idem"; "idempotent"] then each setIdem
  else if in_kw t ["idr:"; "id:"; "identity"] then
    let* n := maybeParens simpleOpName simpleOpName in
    let ids := consts_named s (trim n) in
    iterM (fun o =>
      let* found := anyM (fun i => succeeds (setIdentity s o i)) ids in
      let* u := lastTok in
      when (negb found) (err ["Can't set identity for the operation "; o_name o; at_pos u])) ops
  else if in_kw t ["prec"; "precedence"] then
    let* (_, n) := intLit in
    each (fun o => modAttr o (set_a_prio (Z.of_nat n)))
  else if is_kw t "memo" then ret tt
  else if is_id t && smem (k_image t) ["gather"; "gathering"; "strat"; "strategy"] then
    let gather := starts "g" (k_image t) in
    expect1 "(" ;;
    let* l := repeatM (fun l =>
      let* u := peek in
      if is_kw u ")" then ret (Done l)
      else if is_kw u "," then skipTok ;; ret (Next l)
      else
      let* u := identOrInt in
      let x := k_image u in
      when (gather && negb (smem x ["E"; "e"; "&"])) (err ["expect E e &"; at_pos u]) ;;
      when (negb gather && is_none (parse_int x)) (err ["expect a natural number "; at_pos u]) ;;
      ret (Next (l ++ [x]))) [] in
    expect1 ")" ;;
    if gather then each (setGather l)
    else each (fun o => modAttr o (set_a_strategy (Some (map (fun x => odflt 0%Z (parse_int x)) l))))
  else if is_id t then err ["expect gather or gathering or strat or strategy"; at_pos t]
  else syntaxErr t.

Definition opDecl (m : ModId) (kind : string) : M unit :=
  let isw := String.eqb kind in
  let* start := lastTok in
  let* s := getMod m in
  let* names :=
    if isw "ops" then
      repeatM (fun names =>
        let* e := isNext ":" in
        if (e : bool) then ret (Done names) else
        let* b := accept "(" in
        if (b : bool) then let* n := inParens opName in ret (Next (names ++ [n]))
        else let* n := opName in ret (Next (names ++ tokenize n))) []
    else
      let* b := accept "(" in
      if (b : bool) then
        let* n := inParens opName in ret [if isw "op-as" then cat ["( "; n; " ) "] else n]
      else let* n := opName in ret [n] in
  expect1 ":" ;;
  let* p := peek in
  let* args := if id_or_int p then sortRefs m else ret [] in
  expect1 "->" ;;
  let* res := sortRef m in
  let* ops := foldM (fun ops n =>
    let dup := has_operation s n args res in
    when dup (
      sep ;;
      putLn (cat ["Warning: operation "; if isw "op" then trim n else n; " is already defined at line ";
                  show_nat (k_line start)])) ;;
    if dup && negb (isw "op") then ret ops else
    let* o := located (newOp n args res (Some (m_name s))) (ret (at_line start)) in
    ret (ops ++ [o])) [] names in
  when (isw "op-as") (tokensWhile (fun t => negb (in_kw t ["["; "."])) ;; ret tt) ;;
  let* b := accept "[" in
  when b (repeatM (fun _ : unit =>
    opProperty ops m ;;
    let* e := accept "]" in
    ret (if (e : bool) then Done tt else Next tt)) tt) ;;
  expect1 "." ;;
  located (
    iterM (addOpEqs m) ops ;;
    when (negb (isw "op-as")) (echo (
      let* s := getMod m in
      if isw "ops" then
        let* l := mapM (fun '(i, o) =>
          if S i <? length ops then ret (o_name o ^^ " ")
          else fmap (sdrop 3) (opStr s o)) (zipi ops) in
        ret ("ops " ^^ cat l)
      else fmap (join nl) (mapM (opStr s) ops)))) (ret (at_line start)).

Definition letDecl (m : ModId) : M unit :=
  let* t := identOrInt in
  let* u := ident in
  when (negb (String.eqb (k_image u) "=")) (err ["Expect ""="" "; at_pos u]) ;;
  let* st := termOf m in
  let* mn := modName m in
  catch (
    let* x := parseIn m st in
    let* so := sortOf x in
    let* o := newOp (k_image t) [] so (Some mn) in
    addOp m o ;;
    let* s := getMod m in
    let* c := mkT s o [] in
    let* e := newEqn c x None "" in
    addEquation m (at_home (nm_str mn) (k_line u) e) ;;
    echo (ret (cat ["let "; k_image t; " = "; st])))
    (fun e =>
      if is_fatal e then throw e else
      err [er_msg e; if is_kind_term e then nl else ""; "at line "; show_nat (k_line u); "."]) ;;
  expect1 ".".

(** Cut [left SEP right [if condition]] at the top level. *)
Definition cut_statement (st sp : string) : option nat * option nat :=
  let size := blen st in
  let here p i := String.eqb (String.substring i (blen p) st) p in
  let fix go (n i : nat) (depth : Z) (l : option nat) : option nat * option nat :=
    match n with
    | 0 => (l, None)
    | S n =>
        match char_at st i with
        | None => (l, None)
        | Some c =>
            if ceqb c "(" then go n (S i) (depth + 1)%Z l
            else if ceqb c ")" then go n (S i) (depth - 1)%Z l
            else if here sp i then go n (i + blen sp) depth (if (depth =? 0)%Z then Some i else l)
            else if here " if " i then
              if (depth =? 0)%Z && is_none (find_sub (S size) " then " st i) then (l, Some i)
              else go n (i + 4) depth l
            else go n (S i) depth l
        end
    end in
  go (S size) 0 0%Z None.

Definition parsePart (what : string) (line : nat) (whole : string) (x : M TermId) : M TermId :=
  catch x (fun e =>
    if negb (is_kind_term e) then throw e
    else if starts "multiple parsing results" (er_msg e) then
      let rest := match cut (er_msg e) nl with Some (_, r) => nl ^^ r | None => "" end in
      err ["format:There are "; show_nat (er_count e); " parses for "; what; " at line "; show_nat line;
           ":"; nl; "   "; whole; nl; "The first 2 parse trees are:"; rest]
    else err ["format:no parse for "; what; " at line "; show_nat line; ":"; nl; "   "; whole]).

(** [t] has variables that [u] does not have. *)
Definition extraVars (t u : TermId) : M bool :=
  let* vs := varsOf u [] in
  let* ts := varsOf t [] in
  ret (existsb (fun v => negb (memb var_eqb v vs)) ts).

Definition equationDecl (m : ModId) : M unit :=
  let* b := accept "[" in
  let* name :=
    if (b : bool) then let* t := ident in expect1 "]" ;; ret (Some (k_image t)) else ret None in
  let* k := expect ["eq"; "cq"; "ceq"] in
  let line := k_line k in
  let conditional := negb (String.eqb (k_image k) "eq") in
  let* st := termOf m in
  let whole := (if conditional then "cq " else "eq ") ^^ st in
  let '(l, r) := cut_statement st " = " in
  let lhs := match l with Some l => stake l st | None => "" end in
  let rhs := match l, r with
    | Some l, Some r => sdrop (l + 3) (stake r st)
    | Some l, None => sdrop (l + 3) st
    | None, _ => sdrop 2 st
    end in
  let cond := match r with Some r => sdrop (r + 4) st | None => "" end in
  when (sempty lhs || sempty rhs)
    (err ["format:No parse for the equation at line "; show_nat line; ":"; nl; "   "; whole]) ;;
  let* lt := parsePart "LHS of equation" line whole (parseIn m lhs) in
  let* rt := parsePart "RHS of equation" line whole (let* so := sortOf lt in parseInAs m rhs so) in
  let* ct := if sempty cond then ret None
             else fmap Some (parsePart "the condition of equation" line whole (parseIn m cond)) in
  let* mn := modName m in
  let* e := newEqn lt rt ct (nm_str mn) in
  let e := at_home (nm_str mn) line (set_e_name name e) in
  let warn (sp msg : string) : M unit :=
    sep ;;
    putLn (cat ["Warning at line "; show_nat line; ":"; sp; nl; msg; "The equation will be ignored for rewriting."]) ;;
    pushGeneral m e in
  let* is_var := isVarT lt in
  let* extra := extraVars rt lt in
  let* extraC := match ct with Some c => extraVars c lt | None => ret false end in
  (if is_var && is_none ct then warn "" "The left term is a variable. "
   else if (extra : bool) then warn " " ("The RHS has variables not in the LHS. " ^^ nl)
   else if (extraC : bool) then
     warn (if (is_var : bool) then " " else "") ("The condition has variables not in the LHS. " ^^ nl)
   else
     addEquation m e ;;
     if is_some ct then when (negb is_var) (echo (fmap format (eqnStr e)))
     else if conditional then
       sep ;;
       putLn (cat ["Warning at line "; show_nat line; ":"; nl; "use ""cq"" for an unconditional equation."]) ;;
       let* x := eqnStr e in
       putLn ("   " ^^ x)
     else echo (fmap format (eqnStr e))) ;;
  expect1 ".".

Definition membershipDecl (m : ModId) : M unit :=
  let* t := lastTok in
  let* st := termOf m in
  let '(l, r) := cut_statement st " : " in
  let l := odflt 0 l in
  let part x := parsePart "the term" (k_line t) ("mb " ^^ st) (parseIn m x) in
  let* x := part (stake l st) in
  let* c := omapM (fun r => part (sdrop (r + 4) st)) r in
  let sn := match r with Some r => sdrop (l + 3) (stake r st) | None => trim (sdrop (l + 2) st) end in
  let* s := getMod m in
  match sort_named s sn with
  | [] => err [none_found t s; at_line t]
  | _ :: _ :: _ as sorts => err [many_found (length sorts) t s; at_line t]
  | [sub] =>
      let* vs := varsOf x [] in
      let* cs := match c with Some c => varsOf c [] | None => ret [] end in
      let bad := filter (fun v => negb (memb var_eqb v vs)) cs in
      iterM (fun _ => putLn (cat ["Warning at line "; show_nat (k_line t); ": "; nl;
        "The condition has variables not in the term. "; nl;
        "The membership definition will be ignored for rewriting."])) bad ;;
      let* sup := sortOf x in
      when (is_nil bad) (
        when (negb (is_sub s sub sup))
          (err [s_name sub; " is not a subsort of "; s_name sup; at_line t]) ;;
        attempt (
          let* so := newOp sn [] univSort (Some mBOBJ) in
          let* so := mk0 so [] in
          let* f := setsortOp in
          let* rhs := mkT s f [so; x] in
          let* is_var := isVarT x in
          let* lhs :=
            if (is_var : bool) then
              let* o := newOp (cat ["r:"; s_name sup; ">"; s_name sub; "(_)"]) [sup] sub (Some mBOBJ) in
              modAttr o (set_a_info sysRetract) ;;
              mkT s o [x]
            else ret x in
          let* e := newEqn lhs rhs c "" in
          let* mn := modName m in
          addEquation m (at_home (nm_str mn) (k_line t) e))) ;;
      expect1 "."
  end.

Definition defDecl (m : ModId) : M unit :=
  let* t := ident in
  expect1 "is" ;;
  let* x := modExpr (Some m) in
  expect1 "." ;;
  located (
    let* d := getMod x in
    let a := principal d in
    let* mn := modName m in
    let b := sort_in (k_image t) mn in
    let* x := changeSort x (m_name d) a b in
    let n := atom (k_image t) in
    let* old := modName x in
    let* x := changeModuleName x old n n in
    importModule m x ;;
    when (s_sys a && String.eqb (s_name a) "Id")
      (modMod m (upd_m_qid (fun q => Some (odflt [] q ++ [b]))))) (ret ("," ^^ at_line t)).

Definition printComment (t : Token) : M unit := fsep ;; putLn ("***> " ^^ k_image t).

(** One declaration in a module; false if there is none. *)
Definition modElt (m : ModId) : M bool :=
  let* t := peek in
  let take (x : M unit) : M bool := skipTok ;; x ;; ret true in
  let isw := in_kw t in
  if is_kind Comment t then take (printComment t)
  else if isw ["["; "eq"; "cq"; "ceq"] then equationDecl m ;; ret true
  else if isw ["pr"; "protecting"] then take (importDecl m "protecting")
  else if isw ["ex"; "extending"] then take (importDecl m "extending")
  else if isw ["us"; "using"; "inc"; "including"] then take (importDecl m "including")
  else if isw ["sort"; "sorts"] then take (sortsDecl m)
  else if isw ["dsort"; "dsorts"] then take (
    let* s := getMod m in
    when (negb (m_ty s =? 2)) (err ["""dsort"" only can be used in bth,"; at_pos t]) ;;
    let* l := tokensWhile is_id in
    iterM (fun t => addSort m (sort_in (k_image t) (m_name s))) l ;;
    expect1 ".")
  else if isw ["subsort"; "subsorts"] then take (subsortDecl m)
  else if isw ["var"; "vars"] then take (varDecl m)
  else if isw ["vars-of"] then take (varImport m)
  else if isw ["op"; "ops"; "op-as"] then take (opDecl m (k_image t))
  else if isw ["dfn"; "define"] then take (defDecl m)
  else if isw ["let"] then take (letDecl m)
  else if isw ["mb"] then take (membershipDecl m)
  else ret false.

(** [NAME[PARAMETERS] is DECLARATIONS] *)
Definition moduleDecl (ty : nat) : M ModId :=
  let* n := modId in
  let* m := newMod ty (atom n) in
  let* s := getS in
  when (n_boolInclude s) (let* b := createBool in importModule m b) ;;
  let* levels := repeatM (fun levels =>
    let* b := accept "[" in
    if (b : bool) then
      parameters m ;;
      let* d := getMod m in
      ret (Next (levels ++ [length (m_paraNames d)]))
    else ret (Done levels)) [] in
  when (negb (is_nil levels)) (modMod m (set_m_levels (Some levels))) ;;
  let* d := getMod m in
  let* high := anyM isParameterized (m_paraMods d) in
  when high (
    let* b := getPoolMods in
    (* short names (pr B is ...) of other modules stay out: they are worked
       out again for every instance, and may have the same name here *)
    modMod m (set_m_bindings (Some (filter (fun p =>
      negb (is_atom (fst p) && negb (is_nil (nm_subs (fst p))))) b)))) ;;
  expect1 "is" ;;
  let* b := modElt m in
  when (negb b) (let* t := peek in syntaxErr t) ;;
  repeatM (fun _ : unit => let* b := modElt m in ret (if (b : bool) then Next tt else Done tt)) tt ;;
  ret m.
