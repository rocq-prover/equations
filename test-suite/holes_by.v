(** Right-hand sides [by tac] and [by { tac1. ... tacn. }]: holes filled by
    tactics. The goals left are reported as holes. *)

From Equations Require Import Equations.

(** A tactic solving the goal: no hole is left *)
Equations f (n : nat) : nat :=
  | 0 => by exact 0
  | S n => by exact n.

Example f_test : f 3 = 2.
Proof. reflexivity. Qed.

(** Tactics building a term with a proof *)
Equations g (n : nat) : { m : nat | m = n } :=
  | n => by (exists n; reflexivity).

(** A tactic leaving goals: they are reported as holes *)
Equations h (n : nat) : nat * nat :=
  | n => by { split. exact 0. exact 1. }.

(** A failing tactic: reported, and the hole remains *)
Equations k (n : nat) : nat :=
  | n => by exact 0.

(** A script, solving the goal *)
Equations l (n : nat) : nat * bool :=
  | n => by {
      split.
      exact n.
      exact true.
    }.

Example l_test : l 2 = (2, true).
Proof. reflexivity. Qed.

(** A script leaving goals *)
Equations m (n : nat) : nat * bool :=
  | n => by {
      split.
      exact n.
    }.

(** [by] between clauses in [f pats := rhs;] style *)
Equations p (n : nat) : nat :=
  p 0 := by exact 1;
  p (S n) := by (apply S; exact n).

Example p_test : p 0 = 1 /\ p 2 = 2.
Proof. split; reflexivity. Qed.

(** [by] anywhere in terms *)
Equations g' (n : nat) : { m : nat | m = n } :=
  | n => exist _ n (by reflexivity).

(** Under binders: the context of the goal includes [x] *)
Equations q (n : nat) : nat -> nat :=
  | n => fun x => by exact (x + n).

Example q_test : q 1 2 = 3.
Proof. reflexivity. Qed.

(** In [where] clauses, and scripts inside terms *)
Equations r (n : nat) : nat * nat :=
  | n => (aux n, by { exact n. })
    where aux (m : nat) : nat :=
    | m => by exact (S m).

Example r_test : r 1 = (2, 1).
Proof. reflexivity. Qed.

(** Outside Equations definitions, [by] is rejected *)
Fail Definition s : nat := by exact 0.

Print Assumptions f.


From Stdlib Require Import Lia.
From Stdlib Require Import Vector.
From Stdlib Require Import EqdepFacts.
Import EqNotations.
Arguments cons {A} a {n} v : rename.
Arguments nil {A}.
Notation " < A >[ n ] " := (Vector.t A n) (format "< A >[ n ]").

Equations vapp {A} {n m} (v : Vector.t A n) (w : Vector.t A m) : Vector.t A (n + m) :=
  | nil, w => w
  | cons h t0, w => cons h (vapp t0 w).

Equations vrev_acc {A} {n m} (v : <A>[n]) (w : <A>[m]) : <A>[n + m] := 
  | nil, w => w
  | cons a t0, w => rew by lia in vrev_acc t0 (cons a w).

From Stdlib Require Import Arith.

Equations vrev {A n} (v : <A>[n]) : <A>[n] := 
  vrev v := rew (by now rewrite Nat.add_0_r) in vrev_acc v nil.

Lemma vrev_invol {A n} (v : <A>[n]) : vrev (vrev v) = v.
Proof.
  funelim (vrev v).
  unfold eq_ind_r, eq_ind.
Abort.