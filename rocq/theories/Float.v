(** Double-precision floats, and Java's text form of them.

    Floats are the standard library's [spec_float], computed in Rocq.  Only
    the transcendental functions come from the program that runs the
    interpreter. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith SpecFloat.
From Bobj Require Import Util.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition prec53 : Z := 53.
Definition emax1024 : Z := 1024.
Definition fadd := SFadd prec53 emax1024.
Definition fsub := SFsub prec53 emax1024.
Definition fmul := SFmul prec53 emax1024.
Definition fdiv := SFdiv prec53 emax1024.
Definition fsqrt := SFsqrt prec53 emax1024.
(** Nearest float to [m * 2^e]. *)
Definition float_of (m e : Z) : spec_float := binary_normalize prec53 emax1024 m e false.
Definition f0 : spec_float := S754_zero false.
Definition f1 : spec_float := float_of 1 0.
Definition fneg := SFopp.
Definition fabs := SFabs.
Definition feqb := SFeqb.
Definition fltb := SFltb.
Definition fleb := SFleb.

Record FloatExt := {
  fx_exp : spec_float -> spec_float;
  fx_log : spec_float -> spec_float;
  fx_sin : spec_float -> spec_float;
  fx_cos : spec_float -> spec_float;
  fx_atan : spec_float -> spec_float
}.

(** Nearest float to [n * 10^e], for [n >= 0].  For a negative exponent the
    quotient gets at least 64 digits, and a last digit that says whether
    something is missing. *)
Definition of_scientific (n e : Z) : spec_float :=
  if n =? 0 then f0
  else if 0 <=? e then
    if 400 <? e then S754_infinity false else float_of (n * 10 ^ e) 0
  else if e <? -400 - Z.log2 n then f0
  else
    let d := 10 ^ (- e) in
    let k := Z.max 0 (66 + Z.log2 d - Z.log2 n) in
    let '(q, r) := Z.div_eucl (n * 2 ^ k) d in
    float_of (2 * q + (if r =? 0 then 0 else 1)) (- k - 1).

(** [Float.parseFloat] accepts the token. *)
Definition is_float (s : string) : bool :=
  let s := if starts "-" s || starts "+" s then sdrop 1 s else s in
  if String.eqb s "NaN" || String.eqb s "Infinity" then true else
  let s := if ends "f" s || ends "F" s || ends "d" s || ends "D" s then drop_right 1 s else s in
  let '(m, e) :=
    match split_char "e" s with
    | [m; e] => (m, Some e)
    | _ => match split_char "E" s with [m; e] => (m, Some e) | _ => (s, None) end
    end in
  let exp_ok :=
    match e with
    | None => true
    | Some e =>
        let e := if starts "-" e || starts "+" e then sdrop 1 e else e in
        negb (sempty e) && all_digits e
    end in
  exp_ok &&
  match split_char "." m with
  | [a] => negb (sempty a) && all_digits a
  | [a; b] => all_digits a && all_digits b && negb (sempty a && sempty b)
  | _ => false
  end.

(** [Double.parseDouble] for these tokens. *)
Definition parse_float (s : string) : spec_float :=
  let '(neg, s) :=
    if starts "-" s then (true, sdrop 1 s)
    else if starts "+" s then (false, sdrop 1 s) else (false, s) in
  let s := of_chars (map (fun c => if ceqb c "E" then "e"%char else c) (chars s)) in
  if String.eqb s "NaN" then S754_nan
  else if String.eqb s "Infinity" then S754_infinity neg
  else
    let s := if ends "f" s || ends "d" s || ends "F" s || ends "D" s then drop_right 1 s else s in
    let '(m, e) := match split_char "e" s with [m; e] => (m, e) | _ => (s, "0") end in
    let '(a, b) := match split_char "." m with [a; b] => (a, b) | _ => (m, "") end in
    let n := value_of (a ^^ b) in
    let ex := (if starts "-" e then - value_of (sdrop 1 e)
               else value_of (if starts "+" e then sdrop 1 e else e)) - Z.of_nat (blen b) in
    let f := of_scientific n ex in
    if (neg : bool) then fneg f else f.

(** The shortest decimal [d.ddd * 10^k] that reads back as the float
    [m * 2^e], as its digits and [k]. *)
Definition shortest (m e : Z) : Z * Z :=
  let num := if 0 <=? e then m * 2 ^ e else m in
  let den := if 0 <=? e then 1 else 2 ^ (- e) in
  let ge k := if 0 <=? k then den * 10 ^ k <=? num else den <=? num * 10 ^ (- k) in
  let digits z := Z.of_nat (blen (show_Z z)) in
  let k := digits num - digits den in
  let k := if ge k then k else k - 1 in
  let k := if ge (k + 1) then k + 1 else k in
  let f := float_of m e in
  let fix try (n : nat) (p : Z) :=
    match n with
    | O => (num, 0)
    | S n =>
        let s := p - 1 - k in
        let '(a, b) := if 0 <=? s then (num * 10 ^ s, den) else (num, den * 10 ^ (- s)) in
        let r := (2 * a + b) / (2 * b) in
        if feqb (of_scientific r (- s)) f then (if r =? 10 ^ p then (1, k + 1) else (r, k))
        else try n (p + 1)
    end in
  try 17%nat 1.

Definition zeros (n : Z) : string := of_chars (repeat "0"%char (Z.to_nat n)).

(** [String.valueOf(double)] *)
Definition java_double (f : spec_float) : string :=
  match f with
  | S754_nan => "NaN"
  | S754_infinity s => if s then "-Infinity" else "Infinity"
  | S754_zero s => if s then "-0.0" else "0.0"
  | S754_finite s m e =>
      let '(n, k) := shortest (Zpos m) e in
      let ds := of_chars (rev (drop_while (ceqb "0") (rev (chars (show_Z n))))) in
      let frac x := if sempty x then "0" else x in
      (if s then "-" else "") ^^
      if (-3 <=? k) && (k <? 7) then
        if 0 <=? k then
          let i := Z.to_nat (k + 1) in
          let ds := ds ^^ zeros (k + 1 - Z.of_nat (blen ds)) in
          stake i ds ^^ "." ^^ frac (sdrop i ds)
        else "0." ^^ zeros (- k - 1) ^^ ds
      else stake 1 ds ^^ "." ^^ frac (sdrop 1 ds) ^^ "E" ^^ show_Z k
  end.
