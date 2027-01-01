(** The interpreter run by Rocq itself, without extraction. *)
From Stdlib Require Import String List ZArith.
From Bobj Require Import Util Float State Commands Laws.
Import ListNotations.
Local Open Scope string_scope.

Definition nofloat (x : SpecFloat.spec_float) := x.

(** The counter of the output counts the texts with [want]. *)
Definition host (input : list string) (want : string) : Host :=
  mkHost (fun _ => None) (fun _ => false) (fun _ => None) (fun n => nth_error input n)
    (fun _ => 0%Z) (fun n s => if has_sub s want then S n else n)
    {| fx_exp := nofloat; fx_log := nofloat; fx_sin := nofloat; fx_cos := nofloat; fx_atan := nofloat |}.
Definition answers (input : list string) (want : string) : string * nat :=
  run (host (map (fun l => l ++ nl) input) want) 3000 400 "/" [] false.

Example addition :
  answers ["obj N is sort N . op 0 : -> N . op s_ : N -> N . op _+_ : N N -> N .";
           "vars X Y : N . eq X + 0 = X . eq X + s Y = s(X + Y) . endo";
           "red s 0 + s s 0 ."; "q"] "result N: s (s (s 0))" = ("", 1).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions sub_add_irrefl.
Print Assumptions run.
