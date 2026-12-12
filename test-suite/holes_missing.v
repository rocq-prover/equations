(** Missing clauses: the non-exhaustiveness error lists all the missing
    cases, with a quickfix adding the missing clauses (with holes as
    right-hand sides) after the last clause of their block. The expected
    quickfixes are given in comments, they are printed by
    [rocq compile -test-mode]. *)

From Equations Require Import Equations.

(** Add [| nil, (n :: l)%list ⇒ ?] and [| (n :: l)%list, l' ⇒ ?] *)
Fail Equations f (l l' : list nat) : nat :=
  | nil, nil => 0.

(** Clauses in [f pats := rhs] style: add [; g 0 false ⇒ ?] *)
Fail Equations g (n : nat) (b : bool) : nat :=
  g 0 true := 0;
  g (S n) b := n.

(** In a [with] block: add [| false ⇒ ?], aligned with the block *)
Fail Equations h (n : nat) : nat :=
  | n with Nat.eqb n 0 =>
    | true => 0.

(** In a [where] clause: add [| S n0 ⇒ ?] *)
Fail Equations k (n : nat) : nat :=
  | 0 => 0
  | S n => aux n
    where aux (m : nat) : nat :=
    | 0 => 1.

Inductive vec (A : Type) : nat -> Type :=
  | vnil : vec A 0
  | vcons (a : A) {n} (v : vec A n) : vec A (S n).
Arguments vnil {A}.
Arguments vcons {A} a {n} v.

(** Impossible cases are not added: add [| vcons a v, w ⇒ ?] *)
Fail Equations vzip {A n} (v w : vec A n) : vec (A * A) n :=
  | vnil, vnil => vnil.

(** A definition without clauses: add a first clause [foo n ⇒ ?] *)
Equations foo (n : nat) : nat :=
  foo n ⇒ n.

(** Implicit arguments are not part of the first clause: [app l l' ⇒ ?] *)
Fail Equations app {A} (l l' : list A) : list A := .

(** A definition on an empty type needs no clause *)
Equations efalse (x : False) : nat := .

(** The results of applying the quickfixes are accepted *)
Equations foo' (n : nat) : nat :=
  foo' n ⇒ ?.

Equations f' (l l' : list nat) : nat :=
  | nil, nil => 0
  | nil, (n :: l)%list ⇒ ?
  | (n :: l)%list, l' ⇒ ?.

Equations g' (n : nat) (b : bool) : nat :=
  g' 0 true := 0;
  g' (S n) b := n;
  g' 0 false ⇒ ?.
