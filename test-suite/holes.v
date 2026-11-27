From Equations Require Import Equations.

Equations app {A} (l l' : list A) : list A :=
  | nil, l' => l'
  | cons a l, l' => cons a ?.

Example app_nil : app nil (cons 0 nil) = cons 0 nil.
Proof. reflexivity. Qed.
Print Assumptions app.

Equations f (n : nat) (b : bool) : nat :=
  | 0, b => ?
  | S n, b => g n
    where g : nat -> nat :=
    | m => ?[ m ].

Equations test_with (n : nat) : nat :=
  | n with Nat.eqb n 0 =>
    | true => ?
    | false => 0.

Equations h (n : nat) : nat :=
  | 0 => 0
  | S n => ?
    where k (m : nat) : nat :=
    | m => m.
Open Scope list_scope.
Equations vapp (l l' : list nat) : list nat :=
  | nil, nil => ?[ nil ]
  | nil, n :: l => nil
  | n :: l, l' => ?.
Equations sapp (l l' : list nat) : list nat :=
  sapp l l' := ?.

Inductive vec (A : Type) : nat -> Type :=
  | vnil : vec A 0
  | vcons (a : A) {n} (v : vec A n) : vec A (S n).
Arguments vnil {A}.
Arguments vcons {A} a {n} v.

Equations vhead {A n} (v : vec A (S n)) : A :=
  | v => ?.
