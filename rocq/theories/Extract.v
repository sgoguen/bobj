(** Extraction of the interpreter to OCaml.

    The directives below are trusted.  Beyond the standard library's
    (booleans, lists, strings as OCaml strings, [N]/[Z] as Zarith integers)
    [nat] becomes [int].  The interpreter uses [nat] for ids, positions,
    line numbers and bounds; the numbers of BOBJ programs are [Z]. *)

From Stdlib Require Import List String Ascii Bool Arith NArith ZArith.
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNativeString.
From Stdlib Require Import ExtrOcamlNatInt ExtrOcamlZBigInt.
From Bobj Require Import Util State Commands Web.

(* nat as int.  The type annotations matter for speed: without them OCaml
   uses its polymorphic comparison. *)
Extract Inlined Constant Nat.add => "(+)".
Extract Constant Nat.eqb => "(fun (n : int) m -> n = m)".
Extract Constant Nat.leb => "(fun (n : int) m -> n <= m)".
Extract Constant Nat.ltb => "(fun (n : int) m -> n < m)".
Extract Constant Nat.max => "(fun (n : int) m -> if n < m then m else n)".
Extract Constant Nat.min => "(fun (n : int) m -> if n < m then n else m)".
Extract Constant Init.Nat.sub => "(fun (n : int) m -> if n < m then 0 else n - m)".
Extract Constant Nat.sub => "(fun (n : int) m -> if n < m then 0 else n - m)".
Extract Constant Nat.odd => "(fun n -> n land 1 = 1)".
Extract Constant Nat.even => "(fun n -> n land 1 = 0)".
Extract Constant Nat.div2 => "(fun n -> n lsr 1)".
Extract Constant Nat.modulo => "(fun n m -> if m = 0 then n else n mod m)".
Extract Constant Nat.compare =>
  "(fun (n : int) m -> if n = m then Eq else if n < m then Lt else Gt)".
Extract Inlined Constant List.length => "List.length".
Extract Inlined Constant List.app => "Stdlib.List.append".
(* the function of the standard library is quadratic *)
Extract Inlined Constant List.rev => "Stdlib.List.rev".
Extract Constant N.of_nat => "Big_int_Z.big_int_of_int".
Extract Constant N.to_nat => "Big_int_Z.int_of_big_int".
Extract Constant Z.of_nat => "Big_int_Z.big_int_of_int".
Extract Constant Z.to_nat => "(fun z -> Stdlib.max 0 (Big_int_Z.int_of_big_int z))".

(* integers *)
Extract Constant Z.leb => "Big_int_Z.le_big_int".
Extract Constant Z.ltb => "Big_int_Z.lt_big_int".
Extract Constant Z.gcd => "Big_int_Z.gcd_big_int".

(* characters and strings *)
Extract Constant String.eqb => "(fun (a : string) b -> a = b)".
Extract Constant Ascii.eqb => "(fun (a : char) b -> a = b)".
Extract Constant nat_of_ascii => "Char.code".
Extract Constant ascii_of_nat => "(fun n -> Char.chr (n land 255))".
Extract Inlined Constant String.length => "String.length".
Extract Inlined Constant String.append => "(^)".
Extract Constant String.concat => "String.concat".
Extract Constant String.compare =>
  "(fun a b -> let r = Stdlib.compare (a : string) b in
    if r = 0 then Eq else if r < 0 then Lt else Gt)".
Extract Constant String.get => "(fun n s -> if n < String.length s then Some s.[n] else None)".
Extract Constant String.substring =>
  "(fun n m s -> let l = String.length s in
    if n >= l then """" else String.sub s n (Stdlib.min m (l - n)))".
Extract Constant String.prefix =>
  "(fun p s -> let n = String.length p in
    n <= String.length s && String.sub s 0 n = p)".

Extraction Inline bind ret gets get modify gassed.

Set Extraction Output Directory ".".
Extraction "bobj_core.ml" run web0 webInit webSource webStep.
