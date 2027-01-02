(** Tokens.

    The token manager of the JavaCC grammar: the longest match wins, and
    among matches of the same length the one listed first.  Tokens are read
    on demand.  Positions count bytes, columns count characters. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util Names State.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition keywords : list string :=
  ["obj"; "th"; "bth"; "dth"; "endo"; "endth"; "endb"; "endd"; "end"; "pr"; "protecting"; "ex";
   "extending"; "us"; "use"; "using"; "inc"; "including"; "is"; "sort"; "sorts"; "dsort"; "dsorts";
   "psort"; "subsort"; "subsorts"; "var"; "vars"; "op"; "ops"; "op-as"; "eq"; "cq"; "ceq"; "assoc";
   "comm"; "idem"; "prec"; "idr:"; "id:"; "ncong"; "memo"; "<"; "->"; "."; "vars-of"; ":"; "::";
   "+"; "||"; "to"; "*"; "["; "]"; "dfn"; "red"; "cred"; "solve"; "open"; "openr"; "close"; "view";
   "endv"; "from"; "load"; "apply"; "start"; "at"; "with"; "within"; "print"; "parens"; "of"; "q";
   "pwd"; "cd"; "ls"; "in"; "show"; "make"; "endm"; "let"; "***>"; "cobasis"; "cob"; "cov"; "eof";
   "select"; "set"; "trace"; "on"; "off"; "full"; "parse"; "include"; "reduction"; "reduce"; "time";
   "rules"; "jbo"; "associative"; "commutative"; "ht"; "weiv"; "endview"; "gathering"; "precedence";
   "theory"; "sh"; "quit"; "idempotent"; "object"; "identity"; "define"; "input"; "context"; "case";
   "for"; "morph"; "mb"; "("; ")"; ","].
Definition kw_set : SM.t unit := fold_left (fun h k => SM.add k tt h) keywords (SM.empty _).

(** The character at a position, with the length of its code. *)
Definition decode (b : string) (i : nat) : option (nat * nat) :=
  let byte k := match char_at b (i + k) with Some c => code c - 128 | None => 0 end in
  match char_at b i with
  | None => None
  | Some c =>
      let n := code c in
      Some (if n <? 192 then (n, 1)
            else if n <? 224 then ((n - 192) * 64 + byte 1, 2)
            else if n <? 240 then (((n - 224) * 64 + byte 1) * 64 + byte 2, 3)
            else ((((n - 240) * 64 + byte 1) * 64 + byte 2) * 64 + byte 3, 4))
  end.

Definition id_ranges : list (Z * Z) :=
  [(0xc0, 0xd6); (0xd8, 0xf6); (0xf8, 0x1fff); (0x3040, 0x318f); (0x3300, 0x337f);
   (0x3400, 0x3d2d); (0x4e00, 0x9fff); (0xf900, 0xfaff)]%Z.
Definition id_marks : string := "$_-'+*<>?|=&/^%#!@~;{}\""".
Definition is_id_char (n : nat) : bool :=
  if n <? 128 then
    let c := ascii_of_nat n in is_alpha c || is_digit c || shas id_marks c
  else let z := Z.of_nat n in existsb (fun '(a, b) => (a <=? z)%Z && (z <=? b)%Z) id_ranges.
Definition blank_or_open (n : nat) : bool := (n <? 128) && (is_sp (ascii_of_nat n) || (n =? 40)).

Section Ends.
  Variable b : string.
  Let at' (i : nat) (c : ascii) : bool := match char_at b i with Some d => ceqb d c | None => false end.

  (** End of the longest identifier from [i], or [i].  The positions that
      are reached wait in a list. *)
  Fixpoint ident_go (n : nat) (work : list nat) (best : nat) : nat :=
    match n, work with
    | S n, j :: work =>
        let best := Nat.max best j in
        match decode b j with
        | None => ident_go n work best
        | Some (c, w) =>
            let add x l := if memb Nat.eqb x l then l else l ++ [x] in
            let work := if is_id_char c then add (j + w) work else work in
            let work :=
              match decode b (j + w) with
              | None => work
              | Some (d, w') =>
                  if (((c =? 58) || (c =? 46)) && negb (blank_or_open d))
                     || (negb (blank_or_open c) && negb (c =? 41) && (d =? 58))
                  then add (j + w + w') work else work
              end in
            ident_go n work best
        end
    | _, _ => best
    end.
  Definition ident_end (i : nat) : nat := ident_go (2 * blen b + 2) [i] i.

  Fixpoint skip_go (n : nat) (p : ascii -> bool) (i : nat) : nat :=
    match n with
    | 0 => i
    | S n => match char_at b i with Some c => if p c then skip_go n p (S i) else i | None => i end
    end.
  Definition skip (i : nat) (p : ascii -> bool) : nat := skip_go (S (blen b)) p i.

  Definition one_of (i : nat) (s : string) : bool :=
    match char_at b i with Some c => shas s c | None => false end.
  Definition suffix (i : nat) (s : string) : nat := if one_of i s then S i else i.
  Definition exp_end (i : nat) : nat :=
    if negb (one_of i "eE") then i else
    let j := if one_of (S i) "+-" then i + 2 else S i in
    let k := skip j is_digit in
    if j <? k then k else i.
  Definition is_octal (c : ascii) : bool := is_digit c && (code c <? 56).
  Definition is_hex (c : ascii) : bool := is_digit c || shas "abcdefABCDEF" c.

  Definition int_end (i : nat) : nat :=
    match char_at b i with
    | None => i
    | Some c =>
        if negb (is_digit c) then i
        else if ceqb c "0" then
          let j := if one_of (S i) "xX" then skip (i + 2) is_hex else 0 in
          if i + 2 <? j then suffix j "lL" else suffix (skip (S i) is_octal) "lL"
        else suffix (skip i is_digit) "lL"
    end.
  Definition float_end (i : nat) : nat :=
    let j := skip i is_digit in
    if at' j "." then
      let k := skip (S j) is_digit in
      if (j =? i) && (k =? S j) then i else suffix (exp_end k) "fFdD"
    else if j =? i then i
    else let l := suffix (exp_end j) "fFdD" in if j <? l then l else i.

  (** End of a string or character literal; [k] counts its characters. *)
  Fixpoint quote_go (n : nat) (i : nat) (q : ascii) (one : bool) (j k : nat) : nat :=
    match n, char_at b j with
    | S n, Some c =>
        if ceqb c q then (if one && negb (k =? 1) then i else S j)
        else if (code c =? 10) || (code c =? 13) then i
        else if ceqb c "\" then
          match char_at b (S j) with
          | None => i
          | Some d =>
              if shas "ntbrf\'""" d then quote_go n i q one (j + 2) (S k)
              else if is_octal d then
                quote_go n i q one (Nat.min (skip (S j) is_octal) (j + 4)) (S k)
              else i
          end
        else quote_go n i q one (S j) (if is_cont c then k else S k)
    | _, _ => i
    end.
  Definition quote_end (i : nat) (q : ascii) (one : bool) : nat :=
    if at' i q then quote_go (blen b) i q one (S i) 0 else i.
End Ends.

(** Move over [n] bytes, keeping line and column as JavaCC does. *)
Fixpoint advance (n : nat) (r : Src) : Src :=
  match n with
  | 0 => r
  | S n =>
      let i := r_pos r in
      let r :=
        match char_at (r_buf r) i with
        | None => r
        | Some c =>
            if is_cont c then r else
            let nl := (0 <? i) && match char_at (r_buf r) (i - 1) with Some d => code d =? 10 | None => false end in
            let col := if nl then 0 else r_col r in
            set_r_col (if code c =? 9 then col + (8 - Nat.modulo col 8) else S col)
              (if nl then upd_r_line S r else r)
        end in
      advance n (upd_r_pos S r)
  end.

(** Add a line of standard input, if there is one. *)
Definition readMore : M bool :=
  let* r := getSrc in
  if negb (r_more r) then ret false else
  let* s := get in
  match h_line (s_host s) (s_lines s) with
  | None => ret false
  | Some l => modify (upd_s_lines S) ;; modSrc (upd_r_buf (fun b => b ^^ l)) ;; ret true
  end.

Definition lexError (what : string) : M (Step unit Token) :=
  let* r := getSrc in
  fail EParse (cat ["Lexical error at line "; show_nat (r_line r); ", column "; show_nat (r_col r);
                    ".  Encountered: "; what; " after : """""]).

(** Read the next token. *)
Definition lex : M Token := repeatM (fun _ : unit =>
  let* r := getSrc in
  let b := r_buf r in
  let i := r_pos r in
  let again : M (Step unit Token) := ret (Next tt) in
  let move (n : nat) := modSrc (advance n) in
  match char_at b i with
  | None =>
      let* more := readMore in
      if (more : bool) then again
      else ret (Done (mkToken Eof "" (r_line r) (r_col r) (r_line r) (r_col r) i i))
  | Some c =>
      if is_sp c || (code c =? 12) then move 1 ;; again else
      let star k := match char_at b (i + k) with Some c => ceqb c "*" | None => false end in
      let stars := star 0 && star 1 && star 2 in
      let id := ident_end b i in
      if stars && one_of b (i + 3) "(" && (id <=? i + 4) then
        (* a comment up to the matching end *)
        match find_sub (S (blen b)) ")***" b (i + 4) with
        | Some j => move (j + 4 - i) ;; again
        | None =>
            let* more := readMore in
            if (more : bool) then again else move (blen b - i) ;; lexError "<EOF>"
        end
      else if stars && (id <=? i + 3) then
        (* a comment up to the end of the line *)
        move (skip b i (fun c => negb (code c =? 10) && negb (code c =? 13)) - i) ;; again
      else
      let text a e := String.substring a (e - a) b in
      let width := match decode b i with Some (_, w) => w | None => 1 end in
      (* symbols that are no identifiers: parentheses, commas, brackets, colons, periods *)
      let sym := Nat.max id (i + width) in
      let pick (best : TK * nat) (x : TK * nat) := if snd best <? snd x then x else best in
      let '(kind, stop) := fold_left pick
        [(Int, int_end b i); (Flt, float_end b i); (Other, quote_end b i "'" true);
         (Other, quote_end b i """" false); (Ident, id)]
        (if SM.mem (text i sym) kw_set then (Kw, sym) else (Other, i)) in
      if stop =? i then
        move width ;;
        lexError (cat [""""; text i (i + width); """ (";
                       show_nat match decode b i with Some (n, _) => n | None => 0 end; "),"])
      else
      move width ;;
      let* p := getSrc in
      move (stop - i - width) ;;
      let* q := getSrc in
      let image := text i stop in
      let t := mkToken kind image (r_line p) (r_col p) (r_line q) (r_col q) i stop in
      if String.eqb image "***>" then
        (* the comment to print goes up to the end of the line *)
        let j := skip b stop (fun c => negb (code c =? 10)) in
        move (Nat.min (S j) (blen b) - stop) ;;
        ret (Done (set_k_kind Comment (set_k_image (text stop j) (set_k_stop (Nat.min (S j) (blen b)) t))))
      else ret (Done t)
  end) tt.
