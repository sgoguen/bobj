(** Commands. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util Names State Signature Term Engine Apply Module Builtin View Cred Lexer Syntax.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition workOpt : M (option ModId) := fmap (fun s => or_else (n_dyn s) (n_cur s)) getS.
(** The open module, or else the current one, or else [BOOL]. *)
Definition workModule : M ModId :=
  let* m := workOpt in
  match m with
  | Some m => ret m
  | None => putLn "Warning: no module input yet, use BOOL instead" ;; createBool
  end.

Definition optDot : M unit := accept "." ;; ret tt.
(** Print a line when reading a file. *)
Definition fputLn (l : list string) : M unit := let* f := inFile in when f (putLn (cat l)).
Definition nameStr (m : ModId) : M string := fmap nm_str (modName m).
Definition newCobasis : M unit := modS (set_n_cobasisUpdated true).
Definition ms (a b : Z) : string := show_Z (b - a) ^^ "ms".

(** [obj], [th], [bth] and [dth] *)
Definition defineModule (ty : nat) (word : string) (ends : list string) : M unit :=
  cleanCache ;;
  modS (fun s => set_n_dyn None (set_n_para [] s)) ;;
  let* m := moduleDecl ty in
  expect ends ;;
  let* n := modName m in
  let* f := inFile in
  when f (sep ;; putLn (cat [word; " "; nm_str n])) ;;
  let* old := poolFind n in
  when (is_some old) (putLn ("Warning: redefining module " ^^ nm_str n)) ;;
  saveModule m ;;
  modS (fun s => set_n_cur (Some m) (set_n_para [] s)) ;;
  newCobasis.

Definition makeModule : M unit :=
  cleanCache ;;
  modS (fun s => set_n_dyn None (set_n_para [] s)) ;;
  let* t := ident in
  expect1 "is" ;;
  let* m := modExpr None in
  expect ["endm"; "end"] ;;
  fsep ;;
  fputLn ["make "; k_image t] ;;
  let* x := getMod m in
  let* r := newMod (m_ty x) (atom (k_image t)) in
  importModule r m ;;
  modMod r (fun s =>
    upd_m_protects (fun l => l ++ m_protects x)
      (upd_m_extends (fun l => l ++ m_extends x)
        (upd_m_uses (fun l => l ++ m_uses x)
          (set_m_paraNames (m_paraNames x)
            (set_m_paraMods (m_paraMods x)
              (set_m_levels (m_levels x)
                (upd_m_bindings (or_else (m_bindings x)) s))))))) ;;
  saveModule r ;;
  modS (fun s => set_n_cur (Some r) (set_n_dyn None s)) ;;
  newCobasis.

Definition viewCommand : M unit :=
  modS (fun s => set_n_dyn None (set_n_para [] s)) ;;
  let* v := viewDecl in
  let* t := expect ["endv"; "end"; "weiv"; "endview"] in
  modS (set_n_para []) ;;
  located (validate v) (ret (at_pos t)) ;;
  let* d := getView v in
  let n := v_name d in
  let* s := getS in
  sep ;;
  putLn (cat [if is_some (lookupP String.eqb (n_views s) n) then "Warning: redefining view " else "view "; n]) ;;
  modS (upd_n_views (fun l => putP String.eqb l n v)).

Definition openCommand (word : string) : M unit :=
  cleanCache ;;
  let copy m := if String.eqb word "open" then cloneMod m else setProp m "save" "" ;; ret m in
  let* b := accept "." in
  if (b : bool) then
    let* s := getS in
    match n_cur s with
    | None => putLn "Error: no last module"
    | Some m => let* m := copy m in modS (set_n_dyn (Some m))
    end ;;
    fsep ;;
    fputLn [word]
  else
  let* m := modExpr None in
  expect1 "." ;;
  let* n := nameStr m in
  let* s := getS in
  let* new := copy m in
  modS (set_n_dyn (Some new)) ;;
  if String.eqb word "openr" then fsep ;; fputLn ["openr "; n] else
  match n_dyn s with
  | Some d =>
      let* k := nameStr d in
      sep ;;
      putLn (cat ["Warning: module "; k; " is closed"]) ;;
      putLn (cat [if String.eqb k n then "reopen " else "open "; n])
  | None => fsep ;; fputLn ["open "; n]
  end.

Definition selectCommand : M unit :=
  let* t := lastTok in
  cleanCache ;;
  newCobasis ;;
  let* m := modExpr None in
  expect1 "." ;;
  let* n := nameStr m in
  let* s := getS in
  match n_dyn s with
  | Some d =>
      sep ;;
      let* k := nameStr d in
      if String.eqb k n then
        putLn (cat ["Warning: select open module "; n; " at line "; show_nat (k_line t)]) ;;
        putLn "select command is ignored"
      else
        putLn (cat ["Warning: select module "; n; " when module "; k; " is open at line "; show_nat (k_line t)]) ;;
        putLn (cat ["module "; k; " is closed"]) ;;
        modS (fun s => set_n_dyn None (set_n_cur (Some m) s)) ;;
        putLn ("select " ^^ n)
  | None =>
      modS (set_n_cur (Some m)) ;;
      fsep ;;
      fputLn ["select "; n]
  end.

Definition closeCommand : M unit :=
  let* s := getS in
  match n_dyn s with
  | None => putLn "Warning: all modules are closed"
  | Some d =>
      modMod d (set_m_mask []) ;;
      let* save := getProp d "save" in
      let* n := modName d in
      when (is_some save && is_atom n) (
        saveModule d ;;
        dropProp d "save" ;;
        modS (set_n_cur (Some d))) ;;
      modS (set_n_dyn None) ;;
      fsep ;;
      fputLn ["close"] ;;
      newCobasis
  end.

(** Run [x]; print an error of the term parser with [h]. *)
Definition onTermError (x : M unit) (h : Err -> M unit) : M unit :=
  catch x (fun e => if is_kind_term e then sep ;; h e else throw e).
Definition lineNow : M string := lastly (fun t => show_nat (k_line t)).
Definition termError (e : Err) : M unit :=
  let* l := lineNow in
  putLn (cat [er_msg e; if 0 <? er_count e then nl else ""; "at line "; l; "."]).

Definition parseCommand : M unit :=
  let* m := workModule in
  let* st := termOf m in
  expect1 "." ;;
  fsep ;;
  fputLn ["parse: "; format_at 13 st] ;;
  onTermError (
    let* t0 := now in
    let* t := parseIn m st in
    let* t1 := now in
    putLn ("time: " ^^ ms t0 t1) ;;
    putLn "result:" ;;
    let* s := getMod m in
    let* x := structT s t false in
    putLn x) termError.

Definition reduceCommand : M unit :=
  cleanCache ;;
  let* b := accept "in" in
  let* m :=
    if (b : bool) then
      let* t := peek in
      let* u := peekN 2 in
      let named := is_id t && is_kw u "is" in
      when named (skipTok ;; skipTok) ;;
      let* m := modExpr None in
      when named (
        let* c := cloneMod m in
        modMod c (set_m_name (atom (k_image t))) ;;
        saveModule c) ;;
      cleanCache ;;
      modS (set_n_dyn (Some m)) ;;
      expect1 ":" ;;
      ret m
    else workModule in
  let* st := termOf m in
  expect1 "." ;;
  onTermError (
    let* t0 := now in
    let* t := parseIn m st in
    modS (set_n_term (Some t)) ;;
    let* t1 := now in
    let* n := nameStr m in
    sep ;;
    let* x := strT t in
    putLn (cat ["reduce in "; n; " : "; format_at (9 + slen n) x]) ;;
    flush ;;
    let* g := newEngine m in
    modSt (set_x_nonterm false) ;;
    let* r := reduce g t in
    let* so := fmap s_name (sortOf r) in
    let short := match cut so "." with Some (a, _) => a | None => so end in
    let* x := strFull r in
    putLn (cat ["result "; short; ": "; format_at (9 + slen so) x]) ;;
    let* t2 := now in
    putLn (cat ["rewrite time: "; ms t1 t2; "       parse time: "; ms t0 t1]) ;;
    let* st := getSt in
    when (x_nonterm st) (putLn "Warning: non-termination corrected")) termError.

Definition credCommand : M unit :=
  let* b := accept "with" in
  when b (err ["""cred with"" is not supported"]) ;;
  let* m := workModule in
  let* st := termOf m in
  expect1 "." ;;
  onTermError (
    when (has_sub st " if ") (err ["""cred"" with a condition is not supported"]) ;;
    let* t0 := now in
    let* t := parseIn m st in
    let* t1 := now in
    let* d := getT t in
    let* ok := match t_head d with
               | HOp o => let* sys := is_sys_op o in ret (sys && String.eqb (o_name o) "_ == _")
               | HVar _ => ret false end in
    when (negb ok) (err ["no behavioral rewrite can be done"]) ;;
    let* ks := subsOf d in
    let* n := nameStr m in
    sep ;;
    let* x := strT t in
    putLn (cat ["c-reduce in "; n; " : "; format_at (15 + slen n) x]) ;;
    let* so := sortOf ks!!0 in
    let* s := getS in
    when (n_cobasisUpdated s && is_hidden so) (
      let* ops := cobasisFor m so in
      when (negb (is_nil ops)) (
        let* md := getMod m in
        putLn (cat ["using cobasis for "; n; ":"]) ;;
        iterM (fun o => let* x := opStr md o in putLn ("   " ^^ x)) ops ;;
        putLn "   ---------------------------------------") ;;
      modS (set_n_cobasisUpdated false)) ;;
    flush ;;
    let* t2 := now in
    let* on := recording in
    let* ok :=
      if (on : bool) then
        (* the trace goes to the recorder as well, or only there *)
        let* before := gets s_out in
        modify (set_s_out []) ;;
        let* ok := behavioralReduce m ks!!0 ks!!1 true in
        let* log := gets s_out in
        modify (set_s_out (if n_trace s then log ++ before else before)) ;;
        modRec (set_c_log (cat (rev log))) ;;
        ret ok
      else behavioralReduce m ks!!0 ks!!1 (n_trace s) in
    putLn (if (ok : bool) then "result: true" else "result: false") ;;
    let* t3 := now in
    putLn (cat ["c-rewrite time: "; ms t2 t3; "     parse time: "; ms t0 t1]))
    (fun e => putLn (er_msg e) ;; let* l := lineNow in putLn ("at line " ^^ l)).

Definition showCommand : M unit :=
  let* t := peek in
  let* u := if is_id t then peekN 2 else ret inh in
  let noModule := "Warning: no module can be shown" in
  let all := is_id t && is_kw u "rules" in
  if is_kw t "view" then
    skipTok ;;
    let* n := ident in
    expect1 "." ;;
    sep ;;
    let* s := getS in
    match lookupP String.eqb (n_views s) (k_image n) with
    | Some v => let* x := viewStr v in putLn (nl ^^ x)
    | None => putLn (cat ["Warning: no view with the name "; k_image n; " is found"])
    end
  else if is_kw t "time" then
    skipTok ;;
    optDot ;;
    let* s := getS in
    let* k := now in
    sep ;;
    putLn (cat ["elapsed time "; if n_timeChecked s then "since the last time check" else "from the beginning";
                " : "; ms (n_time s) k]) ;;
    modS (fun s => set_n_time k (set_n_timeChecked true s))
  else if is_kw t "rules" || all then
    when (all && negb (String.eqb (k_image t) "all")) (err ["expect ""all"""; at_pos t]) ;;
    when all skipTok ;;
    skipTok ;;
    optDot ;;
    sep ;;
    let* s := getS in
    match n_dyn s, n_cur s with
    | Some m, _ => let* x := showRules m all in putLn (cat ["rules in the current module:"; nl; nl; x])
    | None, Some m =>
        let* n := nameStr m in
        let* x := showRules m all in putLn (cat ["rules in "; n; ":"; nl; nl; x])
    | None, None => putLn noModule
    end
  else if is_kw t "." then
    skipTok ;;
    sep ;;
    let* m := workOpt in
    match m with
    | Some m => let* x := moduleStr m in putLn (nl ^^ x)
    | None => putLn noModule
    end
  else if in_kw t ["cob"; "cobasis"] then
    skipTok ;;
    let* p := peek in
    let* n := if is_id p then fmap Some next else ret None in
    expect1 "." ;;
    let* m := workOpt in
    match m with
    | None => putLn noModule
    | Some m =>
        let* d := getMod m in
        let here t := " in the current module," ^^ at_end t in
        let* so :=
          match n with
          | Some t =>
              match filter (fun x => is_hidden x && String.eqb (s_name x) (k_image t)) (m_sorts d) with
              | [so] => ret so
              | [] => err ["No hidden sort "; k_image t; here t]
              | _ => err ["Multiple hidden "; k_image t; here t]
              end
          | None =>
              let so := principal d in
              let* u := lastTok in
              when (negb (is_hidden so)) (err ["No hidden "; sort_text so; here u]) ;;
              ret so
          end in
        fsep ;;
        putLn (cat ["The cobasis for "; sort_str d so; " is: "]) ;;
        let* ops := cobasisFor m so in
        iterM (fun o => let* x := opStr d o in putLn ("   " ^^ x)) ops
    end
  else if starts_mod_expr t then
    let* m := modExpr None in
    expect1 "." ;;
    sep ;;
    let* x := moduleStr m in
    putLn (nl ^^ x)
  else syntaxErr t.

Definition setCommand : M unit :=
  let onOff : M bool := let* t := expect ["on"; "off"] in ret (String.eqb (k_image t) "on") in
  let word (b : bool) := if b then "on" else "off" in
  let* t := next in
  (if is_kw t "trace" then
    let* b := onOff in
    modSt (set_x_trace b) ;;
    (* as in the original, [set cred trace off] ends the trace of [cred] *)
    when b (modS (set_n_trace b))
  else if is_kw t "cred" then
    expect1 "trace" ;;
    let* b := onOff in
    modS (set_n_trace b)
  else if is_kw t "print" then
    expect1 "with" ;;
    expect1 "parens" ;;
    let* b := onOff in
    fsep ;;
    putLn ("ignore: set print with parens " ^^ word b)
  else if is_kw t "include" then
    let* t := ident in
    when (negb (String.eqb (k_image t) "BOOL")) (err ["expect BOOL"; at_pos t]) ;;
    let* b := onOff in
    modS (set_n_boolInclude b) ;;
    fsep ;;
    fputLn ["set include BOOL "; word b]
  else if is_kw t "show" then
    let* t := ident in
    let* b := onOff in
    (if String.eqb (k_image t) "retract" then modSt (set_x_showRetract b)
     else err ["""set show "; k_image t; """ is not supported"]) ;;
    fsep ;;
    fputLn ["set show "; k_image t; " "; word b]
  else err ["this setting is not supported"; at_pos t]) ;;
  optDot.

Definition nameTok : M string :=
  let* t := next in if is_eof t then syntaxErr t else ret (k_image t).

(** Give a name to the last term: [call-that NAME .] *)
Definition callThat : M unit :=
  let* n := nameTok in
  expect1 "." ;;
  let* t := lastTok in
  let* s := getS in
  match n_term s, n_dyn s with
  | None, _ => err ["no term is define for ""call-that"""; at_pos t]
  | _, None => err ["no module is open for ""call-that"""; at_pos t]
  | Some x, Some m =>
      located (
        let* so := sortOf x in
        let* o := newOp n [] so None in
        let* c := mk0 o [] in
        let* e := newEqn c x None "" in
        addOp m o ;;
        addEquation m e) (ret (at_pos t))
  end.

Definition by_name (n : string) (e : Equation) : bool := oeqb String.eqb (e_name e) (Some n).
Definition ruleNumber (m : ModId) (n : string) : M (option Equation) :=
  match parse_int n with Some i => getRule m (Z.to_nat i) | None => ret None end.

Definition maskCommand : M unit :=
  repeatM (fun _ : unit =>
    let* t := ident in
    let x := k_image t in
    let* s := getS in
    match n_dyn s with
    | None => err ["no module is open"; at_pos t]
    | Some m =>
        if starts "." x then
          let n := sdrop 1 x in
          let* d := getMod m in
          let* e := match find (by_name n) (m_eqs d) with
                    | Some e => ret (Some e) | None => ruleNumber m n end in
          match e with
          | Some e => modMod m (upd_m_mask (fun l => l ++ [e]))
          | None => err ["no equation with name "; n; at_end t]
          end
        else if String.eqb x "all" then modMod m (fun s => set_m_mask (m_eqs s) s)
        else err ["expect an identifier starting with ""."""; at_lc t; "."]
    end ;;
    let* p := peek in
    ret (if is_id p then Next tt else Done tt)) tt ;;
  expect1 ".".

(** * Applying equations by hand *)

(** One selection, as a list from the inside to the outside. *)
Definition selection (at' : bool) : M SelKind :=
  let* t := next in
  if is_kw t "[" then
    let* (_, b) := intLit in
    let* p := peek in
    let* e :=
      if is_id p then
        let* u := next in
        when (negb (String.eqb (k_image u) "..")) (err ["expect "".."""; at_pos u]) ;;
        let* (v, e) := intLit in
        when (e <? b) (err ["the range is empty"; at_pos v]) ;;
        ret e
      else ret b in
    expect1 "]" ;;
    ret (Range b e)
  else if is_kw t "(" then
    let* l := tokensWhile (is_kind Int) in
    expect1 ")" ;;
    ret (Seq (map (fun t => Z.to_nat (odflt 0%Z (parse_int (k_image t)))) l))
  else if is_id t && starts "{" (k_image t) then
    (* the braces may be glued to the numbers *)
    let* text := repeatM (fun text =>
      if ends "}" text then ret (Done text) else
      let* u := next in
      when (is_eof u || is_kw u ".") (syntaxErr u) ;;
      ret (Next (text ^^ k_image u))) (k_image t) in
    let* l := mapM (fun w =>
      match parse_int (trim w) with
      | Some n =>
          when (n <=? 0)%Z (err ["expect a positive number"; at_pos t]) ;;
          ret (Z.to_nat n - 1)
      | None => err ["expect a natural number"; at_pos t]
      end) (split_char "," (drop_right 1 (sdrop 1 text))) in
    ret (SubSel l)
  else if is_id t && smem (k_image t) ["term"; "top"] then ret (if at' then Top else Within)
  else err ["expect ""term"" or ""top""  or a selection "; at_pos t].

(** The equation named by [.NAME], [-.NAME], [MOD.NAME] or a number. *)
Definition ruleNamed (m : ModId) (t : Token) : M (Equation * bool) :=
  let rv := starts "-" (k_image t) in
  let n := if rv then sdrop 1 (k_image t) else k_image t in
  let n := match cut n "." with Some (_, b) => b | None => n end in
  let* s := getMod m in
  let* e := match find (by_name n) (m_eqs s ++ m_geqs s) with
            | Some e => ret (Some e) | None => ruleNumber m n end in
  match e with
  | Some e => ret (e, rv)
  | None => err ["no equation with name "; n; at_end t]
  end.

(** [X = TERM, Y = TERM] *)
Definition bindings (m : ModId) : M (list (string * TermId)) :=
  repeatM (fun r =>
    let* v := ident in
    let* q := ident in
    when (negb (String.eqb (k_image q) "=")) (err ["expect ""="""; at_pos q]) ;;
    let* b := accept "(" in
    let* st :=
      if (b : bool) then
        repeatM (fun '(st, depth) =>
          let* u := next in
          when (is_eof u) (syntaxErr u) ;;
          let depth := if is_kw u "(" then S depth else if is_kw u ")" then depth - 1 else depth in
          ret (if depth =? 0 then Done st else Next (cat [st; k_image u; " "], depth))) ("", 1)
      else fmap k_image identOrInt in
    let* t := lastTok in
    let* x := located (parseIn m st) (ret (at_line t ^^ nl)) in
    let r := putP String.eqb r (k_image v) x in
    let* more := accept "," in
    ret (if (more : bool) then Next r else Done r)) [].

(** The place of a name in a Java hash map of 16 slots. *)
Definition slot (n : string) : Z :=
  let h := fold_left (fun h c => Z.modulo (31 * h + Z.of_nat (code c)) 4294967296)%Z (chars n) 0%Z in
  Z.modulo (Z.lxor h (h / 65536)) 16.

Definition applyCommand : M unit :=
  let* t0 := lastTok in
  let* s := getS in
  match n_term s with
  | None => err ["no term is defined by ""start"" command, "; at_end t0]
  | Some start =>
  let* m := workModule in
  let* g := newEngine m in
  let* t := next in
  let isRed := in_kw t ["red"; "reduction"; "reduce"] in
  let isPrint := is_kw t "print" in
  when (negb (isRed || isPrint || is_id t || is_kind Flt t)) (syntaxErr t) ;;
  let* w := if isRed || isPrint then ret false else accept "with" in
  let* binds := if (w : bool) then bindings m else ret [] in
  let* a := expect ["at"; "within"] in
  let at' := String.eqb (k_image a) "at" in
  let* sel0 := selection at' in
  let* sel := repeatM (fun sel =>
    let* b := accept "of" in
    if negb b then ret (Done sel) else
    let* outer := selection at' in
    (* [S of term] is just [S] *)
    ret (Next (match outer with Top => sel | _ => outer :: sel end))) [sel0] in
  let guarded (x : M unit) : M unit :=
    catch x (fun e =>
      if is_fatal e then throw e else
      let* l := lineNow in err [er_msg e; " at line "; l; "."; nl]) in
  let setTerm (t : TermId) : M unit := modS (set_n_term (Some t)) in
  (* show the new term, or go back when it is a condition that holds *)
  let finish (r : TermId) (pt pr : option nat) : M unit :=
    let fmt p x := match p with Some k => format_at k x | None => x end in
    let* s := getS in
    let* yes := topIs r keyTrue in
    match n_stack s, yes with
    | old :: stack, true =>
        putLn "result: true" ;;
        putLn "condition is satisfied, applying rule" ;;
        putLn "shifting focus back to previous context" ;;
        modS (fun s => set_n_term (Some old) (set_n_stack stack s)) ;;
        let* x := strT old in putLn ("term: " ^^ fmt pt x)
    | _, _ => let* x := strT r in putLn ("result: " ^^ fmt pr x)
    end in
  (if isPrint then
    sep ;;
    putLn ("apply print at " ^^ sel_str sel) ;;
    guarded (
      let* r := select g start sel in
      let* x := strT (match r with Some x => se_sel x | None => start end) in
      putLn ("result: " ^^ format_at 8 x))
  else if isRed then
    sep ;;
    putLn ("apply red at " ^^ sel_str sel) ;;
    guarded (
      let* r := reduceAt g start sel in
      setTerm r ;;
      finish r None None)
  else
    let* (e, rv) := ruleNamed m t in
    let* (h, withs) := foldM (fun '(h, withs) '(n, x) =>
      let* vs := varsOf (if (rv : bool) then e_left e else e_right e) [] in
      let* vs := match e_cond e with Some c => varsOf c vs | None => ret vs end in
      match find (fun v => String.eqb (w_name v) n) vs with
      | None => err ["no variable with name "; n; " in the equation"; at_end t]
      | Some v =>
          let* st := strT x in
          ret (subst_put h v x, withs ++ [cat [n; " = "; st]])
      end) ([], []) (isort (fun a b => (slot (fst a) <? slot (fst b))%Z) binds) in
    sep ;;
    let* x := eqnStr e in
    putLn (cat [if (rv : bool) then "reverse apply: " else "apply: "; format_at 15 x]) ;;
    let* x := strT start in
    putLn ("term: " ^^ format_at 6 x) ;;
    putLn (if at' then "at: " ^^ sel_str sel else "within term") ;;
    when (negb (is_nil withs)) (putLn ("with: " ^^ join ", " withs)) ;;
    guarded (
      let* r := applyRule g start e rv sel h in
      setTerm r ;;
      let* d := getT r in
      match t_cond d with
      | Some c =>
          modT r (set_t_cond None) ;;
          modS (fun s => set_n_term (Some c) (upd_n_stack (cons r) s)) ;;
          putLn "shifting focus to condition" ;;
          let* x := strT c in putLn ("condition: " ^^ x)
      | None => finish r (Some 6) (Some 8)
      end)) ;;
  expect1 "."
  end.

Definition startCommand : M unit :=
  let* m := workModule in
  let* st := termOf m in
  onTermError (
    let* t0 := now in
    let* t := parseIn m st in
    modS (fun s => set_n_term (Some t) (set_n_stack [] s)) ;;
    sep ;;
    let* x := strT t in
    putLn ("start: " ^^ format_at 13 x) ;;
    let* t1 := now in
    putLn ("parse time: " ^^ ms t0 t1)) (fun e => putLn (er_msg e)) ;;
  expect1 ".".

(** * The command loop *)

Definition printErr (e : Err) : M unit :=
  let msg := er_msg e in
  putLn (match er_kind e with
         | EOverflow => msg
         | _ =>
             if starts "multiple parsing results:" msg then msg
             else if starts "format:" msg then sdrop 7 msg
             else if sempty msg then "BOBJ system error" else format msg
         end).

Definition path_in (dir n : string) : string := if starts "/" n then n else cat [dir; "/"; n].

Definition declWords : list string :=
  ["pr"; "protecting"; "ex"; "extending"; "us"; "using"; "inc"; "including"; "sort"; "sorts"; "dsort";
   "dsorts"; "subsort"; "subsorts"; "var"; "vars"; "vars-of"; "op"; "ops"; "op-as"; "eq"; "cq"; "ceq";
   "["; "dfn"; "define"; "let"; "mb"].

Section Batch.
  (** All commands of a file.  The argument only delays the computation: the
      extracted program would unfold all levels of [batch_] without it. *)
  Variable batch : unit -> M unit.

  (** [in FILE] *)
  Definition inCommand : M unit :=
    let* n := nameTok in
    let* s := getS in
    when (negb (n_files s)) (err ["""in"" is not available here: there are no files to read"]) ;;
    let* h := gets s_host in
    let base := path_in (n_dir s) n in
    match find (fun p => is_some (snd p)) (map (fun x => (base ^^ x, h_read h (base ^^ x))) [""; ".bob"; ".obj"]) with
    | Some (path, Some text) =>
        let* nested := inFile in
        when nested (sep ;; putLn ("in " ^^ n)) ;;
        cleanCache ;;
        catch (withSrc (new_src (text ^^ nl) true false) (batch tt) ;;
               when nested (sep ;; putLn ("exiting " ^^ path)))
          (fun e => match er_kind e with EQuit => throw e | _ => sep ;; printErr e end) ;;
        cleanCache ;;
        newCobasis
    | _ => err ["can not find "; n; " in "; n_dir s]
    end.

  (** Read one command.  False if there is none, at the end of the source. *)
  Definition command : M bool :=
    modSt (set_x_depth 0) ;;
    let* t := peek in
    let x := k_image t in
    let isw := in_kw t in
    let isi := fun w => is_id t && String.eqb x w in
    let take (x : M unit) : M bool := skipTok ;; x ;; ret true in
    let unsupported {A} : M A := err [""""; x; """ is not supported"; at_pos t] in
    if is_kind Comment t then take (printComment t)
    else if isi "call-that" then take callThat
    else if isi "mask" then take maskCommand
    else if isi "umask" then take (
      tokensWhile is_id ;;
      expect1 "." ;;
      let* s := getS in
      match n_dyn s with Some m => modMod m (set_m_mask []) | None => ret tt end)
    else if isi "cases" then unsupported
    else if isw ["q"; "quit"] then putLn "Bye." ;; fail EQuit ""
    else if isw ["in"; "input"] then take inCommand
    else if isw ["pwd"] then take (let* s := getS in putLn (n_dir s))
    else if isw ["cd"] then take (
      let* n := nameTok in
      let* s := getS in
      let* h := gets s_host in
      let d := path_in (n_dir s) n in
      if h_isDir h d then modS (set_n_dir d)
      else putLn (n ^^ ": No such file or directory"))
    else if isw ["ls"] then take (
      let* s := getS in
      let* h := gets s_host in
      match h_list h (n_dir s) with
      | Some l => iterM putLn (isort str_ltb l)
      | None => err ["can not read "; n_dir s]
      end)
    else if isw ["show"; "sh"] then take showCommand
    else if isw ["set"] then take setCommand
    else if isw ["obj"; "object"] then take (defineModule 0 "obj" ["endo"; "end"; "jbo"])
    else if isw ["dth"] then take (defineModule 0 "dth" ["end"; "endd"])
    else if isw ["th"; "theory"] then take (defineModule 1 "th" ["endth"; "end"; "ht"])
    else if isw ["bth"] then take (defineModule 2 "bth" ["endb"; "end"])
    else if isw ["make"] then take makeModule
    else if isw ["view"] then take viewCommand
    else if isw ["open"; "openr"] then take (openCommand x)
    else if isw ["close"] then take closeCommand
    else if isw ["select"] then take selectCommand
    else if isw ["parse"] then take parseCommand
    else if isw ["red"; "reduce"] then take reduceCommand
    else if isw ["cred"] then take credCommand
    else if isw ["start"] then take startCommand
    else if isw ["apply"] then take applyCommand
    else if isw ["morph"; "cobasis"; "cob"; "use"] then unsupported
    else if isw declWords then
      let* s := getS in
      let* m :=
        match n_dyn s, n_cur s with
        | Some m, _ => ret m
        | None, None => err ["No module is open "]
        | None, Some m =>
            fsep ;;
            let* n := nameStr m in
            putLn (cat ["opening module "; n; "."]) ;;
            let* c := cloneMod m in
            modS (set_n_dyn (Some c)) ;;
            ret c
        end in
      when (isw ["eq"; "cq"; "ceq"; "["]) cleanCache ;;
      let* r := modElt m in
      newCobasis ;;
      ret r
    else ret false.

  Definition batchBody : M unit :=
    let* more := repeatM (fun _ : unit =>
      let* e := accept "eof" in
      if (e : bool) then ret (Done false) else
      let* b := command in
      if (b : bool) then flush ;; ret (Next tt) else ret (Done true)) tt in
    when more (
      let* t := peek in
      when (negb (is_eof t)) (err ["Unknown token "; k_image t; at_end t])).
End Batch.

Fixpoint batch_ (n : nat) (_ : unit) : M unit :=
  match n with
  | 0 => out_of_gas
  | S n => batchBody (batch_ n)
  end.
Definition batch (_ : unit) : M unit := gassed (fun n => batch_ n tt).

(** Commands from standard input, up to [q] or the end. *)
Definition repl (prompt : bool) : M unit := repeatM (fun _ : unit =>
  when prompt (put "BOBJ> " ;; flush) ;;
  let* e := catch (
      let* b := command batch in
      if (b : bool) then ret false else
      let* t := peek in
      if is_eof t then ret true else syntaxErr t)
    (fun e =>
      match er_kind e with
      | EQuit => throw e
      | _ =>
          printErr e ;;
          (* forget the rest of the input that was read *)
          modSrc (fun r =>
            set_r_toks arr_empty (set_r_cur 0
              (set_r_pos (skip (r_buf r) (r_pos r) (fun c => negb (code c =? 10))) r))) ;;
          ret false
      end) in
  flush ;;
  ret (if (e : bool) then Done tt else Next tt)) tt.

(** Read files, then standard input. *)
Definition runAll (files : list string) (prompt : bool) : M unit :=
  let* t := now in
  modS (set_n_time t) ;;
  initBuiltins ;;
  iterM (fun f =>
    catch (withSrc (new_src (cat ["in "; f; nl]) false false) (command batch ;; ret tt))
      (fun e => match er_kind e with EQuit => throw e | _ => printErr e end) ;;
    flush) files ;;
  repl prompt.

(** The whole program: gives the message of an error that ended it. *)
Definition run (h : Host) (gas maxDepth : nat) (dir : string) (files : list string) (prompt : bool)
    : string * nat :=
  let s := init_state h gas maxDepth dir in
  let '(msg, s) := match runAll files prompt s with Ok _ s => ("", s) | Fail e s => (er_msg e, s) end in
  (msg, match flush s with Ok _ s | Fail _ s => s_flushes s end).
