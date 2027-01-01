(** The built-in modules. *)

From Stdlib Require Import String List Ascii Bool Arith ZArith.
From Bobj Require Import Util Names State Signature Term Module.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** A system operation with a priority, if it is not 0, associative and
    commutative if so marked. *)
Definition sop_with (assoc comm : bool) (m : ModId) (name : string) (args : list Srt) (res : Srt)
    (prio : Z) : M Op :=
  let* mn := modName m in
  let* o := newOp name args res (Some mn) in
  when assoc (setAssoc o) ;;
  when comm (setComm o) ;;
  modAttr o (fun a => set_a_info sysDefault (if (prio =? 0)%Z then a else set_a_prio prio a)) ;;
  addOp m o ;;
  ret o.
Definition sop : ModId -> string -> list Srt -> Srt -> Z -> M Op := sop_with false false.
Definition sop_a : ModId -> string -> list Srt -> Srt -> Z -> M Op := sop_with true false.
Definition sop_ac : ModId -> string -> list Srt -> Srt -> Z -> M Op := sop_with true true.

Definition ssort (name : string) (m : ModId) (k : SKind) : M Srt :=
  let* mn := modName m in
  let s := mk_sort name mn k sysDefault in
  addSort m s ;;
  ret s.

(** A system equation between terms that are built on the way. *)
Definition seqn (m : ModId) (l r : M TermId) (c : option TermId) : M unit :=
  let* l := l in let* r := r in let* e := newEqn l r c sysDefault in pushEqn m e.
Definition seqs (m : ModId) (l : list (M TermId * M TermId)) : M unit :=
  iterM (fun '(l, r) => seqn m l r None) l.

Definition sysMod (name : string) (ty : nat) : M ModId := newMod ty (atom name).
Definition importing (imp : ModId -> ModId -> M unit) (m : ModId) (x : M ModId) : M unit :=
  let* x := x in imp m x.
Definition trueT : M TermId := let* o := trueOp in mk0 o [].
Definition falseT : M TermId := let* o := falseOp in mk0 o [].
Definition sysVar (m : ModId) (name : string) (so : Srt) : M TermId :=
  let* v := newVar name so in addVar m v ;; tVar v.
(** Apply an operation to terms that are built first. *)
Definition app (mk : Op -> list TermId -> M TermId) (o : Op) (l : list (M TermId)) : M TermId :=
  let* l := mapM id l in mk o l.

Definition createTruthValue : M ModId :=
  let* m := sysMod "TRUTH-VALUE" 0 in
  addSort m boolSort ;;
  sop m "true" [] boolSort 0 ;;
  sop m "false" [] boolSort 0 ;;
  ret m.

Definition createTruth : M ModId :=
  let* m := sysMod "TRUTH" 0 in
  importing protectedImport m createTruthValue ;;
  let* t := trueT in
  let* f := falseT in
  let b := boolSort in
  let* u := ssort "Universal" m Plain in
  addSubsort m u b ;;
  let* eq := sop m "_ == _" [u; u] b 2 in
  let* x := sysVar m "X" u in
  seqn m (mk0 eq [x; x]) (ret t) None ;;
  sop m "_ =/= _" [u; u] b 2 ;;
  let* i := sop m "if_then_else_fi" [b; u; u] u 0 in
  let* y := sysVar m "Y" u in
  seqn m (mk0 i [t; x; y]) (ret x) None ;;
  seqn m (mk0 i [f; x; y]) (ret y) None ;;
  let* c := sysVar m "B" b in
  seqn m (mk0 i [c; x; x]) (ret x) None ;;
  ret m.

Definition createBool : M ModId :=
  let* m := sysMod "BOOL" 0 in
  importing protectedImport m createTruth ;;
  let b := boolSort in
  let* t := trueT in
  let* f := falseT in
  let* and := sop_ac m "_ and _" [b; b] b 20 in
  let* or := sop_ac m "_ or _" [b; b] b 30 in
  sop_ac m "_ xor _" [b; b] b 0 ;;
  let* imp := sop m "_ implies _" [b; b] b 0 in
  let* not := sop m "not _" [b] b 10 in
  let var n := let* v := newVar n b in tVar v in
  let* x := var "B" in
  let* x1 := var "B1" in
  let* x2 := var "B2" in
  seqs m [
    (mk0 not [t], ret f);
    (mk0 not [f], ret t);
    (mk0 and [t; x], ret x);
    (mk0 and [f; x], ret f);
    (mk0 or [t; x], ret t);
    (mk0 or [f; x], ret x);
    (mk0 imp [x1; x2], app mk0 or [mk0 not [x1]; ret x2])] ;;
  ret m.

Definition createQid : M ModId :=
  let* m := sysMod "QID" 0 in
  importing protectedImport m createBool ;;
  let* s := ssort "Id" m Plain in
  modMod m (set_m_qid (Some [s])) ;;
  ret m.

Definition createQidl : M ModId :=
  let* m := sysMod "QIDL" 0 in
  importing importModule m createBool ;;
  importing importModule m createQid ;;
  sop m "_<_" [idSort; idSort] boolSort 0 ;;
  ret m.

Definition createTriv : M ModId :=
  let* m := sysMod "TRIV" 1 in
  importing importModule m createTruth ;;
  addSort m (sort_in "Elt" (atom "TRIV")) ;;
  ret m.

Definition createNzNat : M ModId :=
  let* m := sysMod "NZNAT" 0 in
  importing protectedImport m createBool ;;
  let* n := ssort "NzNat" m Plain in
  sop_ac m "_ + _" [n; n] n 0 ;;
  sop m "s _" [n] n 0 ;;
  ret m.

Definition createNat : M ModId :=
  let* m := sysMod "NAT" 0 in
  importing importModule m createBool ;;
  let* nat := ssort "Nat" m Initial in
  let* z := ssort "Zero" m Plain in
  importing protectedImport m createNzNat ;;
  let b := boolSort in
  let* s := getMod m in
  let nz := (m_sorts s)!!4 in
  addSubsort m nat nz ;;
  addSubsort m nat z ;;
  let* s := getMod m in
  let or := (m_ops s)!!6 in
  let* t := trueT in
  let* f := falseT in
  let* zero := sop m "0" [] z 0 in
  let* succ := sop m "s _" [nat] nz 0 in
  let* pred := sop m "p _" [nz] nat 0 in
  let* gt := sop m "_ > _" [nat; nat] b 0 in
  let* lt := sop m "_ < _" [nat; nat] b 0 in
  let* le := sop m "_ <= _" [nat; nat] b 0 in
  let* ge := sop m "_ >= _" [nat; nat] b 0 in
  sop_ac m "_ + _" [nat; nat] nat 0 ;;
  sop_ac m "_ * _" [nat; nat] nat 30 ;;
  sop m "_ div _" [nat; nat] b 30 ;;
  let* eq := sop m "eq" [nat; nat] b 0 in
  let* vn := newVar "N" nat in
  let* vm := newVar "M" nat in
  addVar m vn ;;
  addVar m vm ;;
  let* sg := getMod m in
  let* n := tVar vn in
  let* k := tVar vm in
  let* z := mk0 zero [] in
  let* sn := mk0 succ [n] in
  let* sk := mk0 succ [k] in
  let e (o : Op) (x y : TermId) := mkT sg o [x; y] in
  seqs m [
    (e gt z n, ret f);
    (e gt sn z, ret t);
    (e gt sn sk, e gt n k);
    (e eq n n, ret t);
    (e eq z sn, ret f);
    (e eq sn z, ret f);
    (e eq sn sk, e eq n k)] ;;
  let* l := mk0 eq [n; k] in
  let* c := app mk0 or [mk0 lt [n; k]; mk0 lt [k; n]] in
  seqn m (ret l) (ret f) (Some c) ;;
  seqs m [
    (e lt k z, ret f);
    (e lt z sn, ret t);
    (e lt sn sk, e lt n k);
    (e le sk n, mk0 lt [k; n]);
    (mk0 le [n; k], app mk0 or [mk0 eq [n; k]; mk0 lt [n; k]]);
    (e gt z n, ret f);
    (e gt sn sk, e gt n k);
    (e gt sk z, ret t);
    (e ge n z, ret t);
    (e ge sn sk, e ge n k);
    (e ge z sn, ret f);
    (e ge n n, ret t);
    (app (mkT sg) pred [mkT sg succ [n]], ret n)] ;;
  ret m.

Definition createInt : M ModId :=
  let* m := sysMod "INT" 0 in
  importing protectedImport m createBool ;;
  let* i := ssort "Int" m Plain in
  let* nzi := ssort "NzInt" m Plain in
  importing protectedImport m createNat ;;
  let* s := getMod m in
  let b := boolSort in
  addSubsort m i (m_sorts s)!!4 ;;
  addSubsort m nzi (m_sorts s)!!6 ;;
  addSubsort m i nzi ;;
  sop m "- _" [i] i 20 ;;
  let* succ := sop m "s _" [i] i 0 in
  let* pred := sop m "p _" [i] i 20 in
  sop m "- _" [nzi] nzi 20 ;;
  sop_ac m "_ + _" [i; i] i 40 ;;
  sop_a m "_ - _" [i; i] i 20 ;;
  sop_a m "_ * _" [i; i] i 30 ;;
  iterM (fun n => sop m n [i; i] b 0 ;; ret tt) ["_ < _"; "_ <= _"; "_ > _"; "_ >= _"] ;;
  iterM (fun n => sop m n [i; i] i 0 ;; ret tt) ["_ quo _"; "_ rem _"; "_ divides _"] ;;
  let* vi := newVar "I" i in
  addVar m vi ;;
  sysVar m "J" i ;;
  sysVar m "K" i ;;
  let* v := tVar vi in
  (* the other equations of the original are never added: building the third fails *)
  let* sg := getMod m in
  seqs m [(app (mkT sg) succ [mkT sg pred [v]], ret v); (app (mkT sg) pred [mkT sg succ [v]], ret v)] ;;
  ret m.

Definition createIdentical : M ModId :=
  let* m := sysMod "IDENTICAL" 1 in
  importing protectedImport m createTruth ;;
  let u := univSort in
  sop m "_ === _" [u; u] boolSort 0 ;;
  sop m "_ =/== _" [u; u] boolSort 0 ;;
  ret m.

Definition createFloat : M ModId :=
  let* m := sysMod "FLOAT" 0 in
  importing importModule m createBool ;;
  let* f := ssort "Float" m Plain in
  let b := boolSort in
  sop_ac m "_ + _" [f; f] f 40 ;;
  sop_a m "_ - _" [f; f] f 40 ;;
  sop_a m "_ * _" [f; f] f 30 ;;
  sop m "_ / _" [f; f] f 30 ;;
  iterM (fun n => sop m n [f; f] b 0 ;; ret tt) ["_ < _"; "_ <= _"; "_ > _"; "_ >= _"] ;;
  iterM (fun n => sop m n [f] f 0 ;; ret tt) ["exp"; "log"; "sqrt"; "abs"; "sin"; "cos"; "atan"] ;;
  sop m "pi" [] f 0 ;;
  sop m "- _" [f] f 20 ;;
  importing protectedImport m createInt ;;
  let* s := getMod m in
  addSubsort m f (m_sorts s)!!3 ;;
  ret m.

Definition defaultModule (name : string) : M (option ModId) :=
  match lookupP String.eqb
    [("QID", createQid); ("QIDL", createQidl); ("TRIV", createTriv); ("NAT", createNat);
     ("INT", createInt); ("FLOAT", createFloat); ("BOOL", createBool); ("TRUTH", createTruth);
     ("TRUTH-VALUE", createTruthValue); ("IDENTICAL", createIdentical)] name with
  | Some c => fmap Some c
  | None => ret None
  end.

(** Build the modules that the engine refers to. *)
Definition initBuiltins : M unit :=
  let index (m : ModId) : M (SM.t nat) :=
    let* s := getMod m in
    ret (fold_left (fun h '(i, o) => SM.add (o_key o) i h) (zipi (m_ops s)) (SM.empty _)) in
  let* bool := createBool in
  let* int := createInt in
  let* float := createFloat in
  let* intOps := index int in
  let* floatOps := index float in
  modify (set_s_builtin (mkBuiltin bool intOps floatOps)).
