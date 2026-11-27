(** Holes with a candidate [{! e !}]: give and refine quickfixes. The
    expected quickfixes are given in comments, they are printed by
    [rocq compile -test-mode]. *)

From Equations Require Import Equations.

(** Give, with a recursive call: replace the hole by [cons a (app l l')] *)
Equations app {A} (l l' : list A) : list A :=
  | nil, l' => l'
  | cons a l, l' => {! cons a (app l l') !}.

(** Refine: replace the hole by [cons a ? ?] *)
Equations app2 {A} (l l' : list A) : list A :=
  | nil, l' => l'
  | cons a l, l' => cons a ?.

(** Refine inside a term: replace the hole by [(app3 l ?)] *)
Equations app3 {A} (l l' : list A) : list A :=
  | nil, l' => l'
  | cons a l, l' => cons a (app3 l ?).

(** Using a function defined by a [where] clause: give [S (double n)] *)
Equations f (n : nat) : nat :=
  | 0 => 0
  | S n => {! S (double n) !}
    where double : nat -> nat :=
    | m => m + m.

(** A candidate that does not fit, and one that does not typecheck: no give
    or refine, the warning says why. *)
Equations g (n : nat) : nat :=
  | 0 => {! true !}
  | S n => {! foo !}.

(** The candidate is not part of the definition *)
Print Assumptions app.
