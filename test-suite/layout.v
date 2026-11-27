(** Layout-sensitive parsing of nested equations ([Equations Layout] flag). *)
From Equations Require Import Equations.

Set Equations Layout.

(** A dedented [|] closes the nested [with] block. Without layout, the last
    clause would be parsed as part of the [with] block. *)
Equations f (n : nat) (b : bool) : nat :=
  | S n, b with b =>
    | true => 1
    | false => n
  | 0, _ => 0.

Example f_test : f 2 true = 1 /\ f 2 false = 1 /\ f 0 true = 0.
Proof. repeat split; reflexivity. Qed.

(** Several levels of nesting, closing two blocks at once. *)
Equations g (n m : nat) : nat :=
  | 0, m with m =>
    | 0 with Nat.eqb m 0 =>
      | true => 1
      | false => 2
    | S _ => 3
  | S n, _ => n.

Example g_test : g 0 0 = 1 /\ g 0 1 = 3 /\ g 3 0 = 2.
Proof. repeat split; reflexivity. Qed.

(** The nested block may start on the same line as the [with]. *)
Equations h (n : nat) (b : bool) : nat :=
  | 0, b with b => | true => 1
                   | false => 2
  | S n, _ => n.

Example h_test : h 0 true = 1 /\ h 0 false = 2 /\ h 5 true = 4.
Proof. repeat split; reflexivity. Qed.

(** Equations in [f pats := rhs;] style. *)
Equations k (n : nat) (b : bool) : nat :=
  k 0 b with b =>
    k 0 b true := 1;
    k 0 b false := 2;
  k (S n) b := n.

Example k_test : k 0 true = 1 /\ k 0 false = 2 /\ k 5 true = 4.
Proof. repeat split; reflexivity. Qed.

(** A local [where] attaches to the equation of the block it is indented
    under. Here [aux] is local to the [S n] clause, and the clause after it
    belongs to the outer block. *)
Equations l (n : nat) (b : bool) : nat :=
  | S n, b with b =>
    | true => aux n
      where aux : nat -> nat :=
      | 0 => 10
      | S m => m
    | false => 0
  | 0, _ => 7.

Example l_test : l 1 true = 10 /\ l 3 true = 1 /\ l 3 false = 0 /\ l 0 true = 7.
Proof. repeat split; reflexivity. Qed.

(** Blocks between braces are not affected by layout. *)
Equations m (n : nat) (b : bool) : nat :=
  | 0, b with b => {
| true => 1
| false => 2 }
  | S n, _ => n.

Example m_test : m 0 true = 1 /\ m 0 false = 2 /\ m 5 true = 4.
Proof. repeat split; reflexivity. Qed.

(** A trailing [;] before the final [.] is accepted. *)
Equations p (n : nat) : nat :=
  p 0 := 0;
  p (S n) := n;
.

Unset Equations Layout.

(** Without layout, nested blocks are greedy as before: the [| 0, _] clause
    is part of the [with] block, and fails to parse as a [bool] pattern. *)
Fail Equations f' (n : nat) (b : bool) : nat :=
  | S n, b with b =>
    | true => 1
    | false => n
  | 0, _ => 0.

Equations fib (n : nat) : nat :=
  | 0 ⇒ 1
  | S n with n :=
    | 0 ⇒ 1
    | S n' ⇒ fib n + fib n'.
