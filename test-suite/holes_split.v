(** Interaction holes: [?] and [?[h]] in right-hand sides.

    Unsolved holes are reported by the [equations-hole] warning, with their
    context and goal, and filled with an axiom declared for the function
    ([app_hole] for [app]), so that the definition is still declared. Whole
    right-hand side holes come with case-splitting quickfixes; the expected
    ones are given in comments, they are printed by
    [rocq compile -test-mode]. *)

From Equations Require Import Equations.

(** A hole inside a term: the definition computes up to the hole. *)
Equations app {A} (l l' : list A) : list A :=
  | nil, l' => l'
  | cons a l, l' => cons a ?.

Example app_nil : app nil (cons 0 nil) = cons 0 nil.
Proof. reflexivity. Qed.

(** The axiom of the holes of [app] *)
Check @app_hole nat.
Print Assumptions app.

(** Without holes, no axiom *)
Equations app' {A} (l l' : list A) : list A :=
  | nil, l' => l'
  | cons a l, l' => cons a (app' l l').
Fail Check app'_hole.

(** The axiom is universe polymorphic *)
Check app_hole@{Set}.
Equations holes_types (n : nat) : Type * Type :=
  | n => (?, nat -> ?).
Check holes_types_hole@{Set}.

(** Named holes, and holes in [where] clauses. Quickfixes:
    split b: [| 0, true ⇒ ? | 0, false ⇒ ?]
    split m: [| 0 ⇒ ? | S n0 ⇒ ?] *)
Equations f (n : nat) (b : bool) : nat :=
  | 0, b => ?
  | S n, b => g n
    where g : nat -> nat :=
    | m => ?[gbody].

(** The context of a hole includes the functions defined by [where]
    clauses (here [k : nat -> nat]). *)
Equations h (n : nat) : nat :=
  | 0 => 0
  | S n => ?
    where k (m : nat) : nat :=
    | m => m.

(** Quickfixes:
    split l: [| nil, l' ⇒ ? | (n :: l)%list, l' ⇒ ?]
    split l': [| l, nil ⇒ ? | l, (n :: l0)%list ⇒ ?] *)
Equations vapp (l l' : list nat) : list nat :=
  | l, l' => ?.

(** Quickfixes:
    split l: [sapp nil l' ⇒ ?; sapp (n :: l)%list l' ⇒ ?]
    split l': [sapp l nil ⇒ ?; sapp l (n :: l0)%list ⇒ ?] *)
Equations sapp (l l' : list nat) : list nat :=
  sapp l l' := ?.

Inductive vec (A : Type) : nat -> Type :=
  | vnil : vec A 0
  | vcons (a : A) {n} (v : vec A n) : vec A (S n).
Arguments vnil {A}.
Arguments vcons {A} a {n} v.

(** Impossible constructors are not proposed. Quickfix:
    split v: [| vcons a v ⇒ ?] *)
Equations vhead {A n} (v : vec A (S n)) : A :=
  | v => ?.

(** The results of applying the quickfixes are accepted. *)
Equations vapp' (l l' : list nat) : list nat :=
  | nil, l' => ?
  | (n :: l)%list, l' => ?.

Equations sapp' (l l' : list nat) : list nat :=
  sapp' l nil := ?;
  sapp' l (n :: l0)%list := ?.

Equations vhead' {A n} (v : vec A (S n)) : A :=
  | vcons a v => a.

(** Holes remain visible as axioms. *)
Print Assumptions vapp'.

(** [Equations?] keeps turning holes into goals. *)
Equations? hole_goal (n : nat) : nat :=
  | n => ?.
Proof. exact 0. Defined.
