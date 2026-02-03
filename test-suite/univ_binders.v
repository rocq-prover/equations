(* Definitions with explicit universe binders: the declaration is checked
   against the universes of the programs, not the auxiliary ones of their
   elaboration (e.g. the one of the sort of their type). *)

From Equations.Prop Require Import Equations.
From Stdlib Require Import List Arith Lia.
Import ListNotations.

Module Polymorphic.
  Set Universe Polymorphism.

  (* Structural *)
  Equations plen@{u} {A : Type@{u}} (l : list A) : nat :=
  plen nil := 0;
  plen (cons x xs) := S (plen xs).

  Check plen@{Set}.
  Check plen_equation_2.
  Check plen_elim.

  Lemma plen_length@{u} {A : Type@{u}} (l : list A) : plen l = length l.
  Proof. funelim (plen l); simpl; congruence. Qed.

  (* Two universes, in the type of the result *)
  Equations pmap@{u v} {A : Type@{u}} {B : Type@{v}} (f : A -> B) (l : list A) : list B :=
  pmap f nil := nil;
  pmap f (cons x xs) := f x :: pmap f xs.

  Check pmap@{Set Set}.

  Lemma pmap_length@{u v} {A : Type@{u}} {B : Type@{v}} (f : A -> B) l :
    length (pmap f l) = length l.
  Proof. funelim (pmap f l); simpl; congruence. Qed.

  (* With clause *)
  Equations pfilter@{u} {A : Type@{u}} (p : A -> bool) (l : list A) : list A :=
  pfilter p nil := nil;
  pfilter p (cons x xs) with p x := {
    | true => x :: pfilter p xs
    | false => pfilter p xs }.

  Check pfilter@{Set}.
  Check pfilter_equation_2.

  Lemma pfilter_length@{u} {A : Type@{u}} (p : A -> bool) l :
    length (pfilter p l) <= length l.
  Proof. funelim (pfilter p l); simpl; lia. Qed.

  (* Where clause *)
  Equations prev@{u} {A : Type@{u}} (l : list A) : list A :=
  prev l := go l nil
    where go : list A -> list A -> list A :=
    go nil acc := acc;
    go (cons x xs) acc := go xs (x :: acc).

  Check prev@{Set}.
  Check prev_clause_1_go@{Set}.

  Lemma prev_length@{u} {A : Type@{u}} (l : list A) : length (prev l) = length l.
  Proof.
    apply (prev_elim (fun A l r => length r = length l)
             (fun A l l' acc r => length r = length l' + length acc));
      intros; simpl in *; rewrite ?Nat.add_0_r in *; try lia.
  Qed.

  Inductive ulist@{u} (A : Type@{u}) : Type@{u} :=
  | unil | ucons (a : A) (l : ulist A).
  Arguments unil {A}. Arguments ucons {A}.

  Equations ulength@{u} {A : Type@{u}} (l : ulist A) : nat :=
  ulength unil := 0;
  ulength (ucons _ xs) := S (ulength xs).

  (* Well-founded *)
  Equations wlen@{u} (l : ulist@{u} nat) : nat by wf (ulength l) lt :=
  wlen unil := 0;
  wlen (ucons x xs) := S (wlen xs).

  Check wlen@{Set}.
  Check wlen_equation_2.
  Check wlen_elim.

  Lemma wlen_length@{u} (l : ulist@{u} nat) : wlen@{u} l = ulength l.
  Proof. funelim (wlen l); simp ulength; congruence. Qed.

  Equations wmap@{u} (f : nat -> nat) (l : ulist@{u} nat) : ulist@{u} nat
    by wf (ulength l) lt :=
  wmap f unil := unil;
  wmap f (ucons x xs) := ucons (f x) (wmap f xs).

  Check wmap@{Set}.

  Lemma wmap_length@{u} f (l : ulist@{u} nat) : ulength (wmap@{u} f l) = ulength l.
  Proof. funelim (wmap f l); simp ulength; congruence. Qed.

  (* Well-founded, with a with clause. The recursion is on all the arguments,
     packing [A : Type@{u}]: this needs a universe above [u]. *)
  Equations wfilter'@{u +} {A : Type@{u}} (p : A -> bool) (l : list A) : list A
    by wf (length l) lt :=
  wfilter' p nil := nil;
  wfilter' p (cons x xs) with p x := {
    | true => x :: wfilter' p xs
    | false => wfilter' p xs }.

  Lemma wfilter'_length@{u +} {A : Type@{u}} (p : A -> bool) l :
    length (wfilter' p l) <= length l.
  Proof. funelim (wfilter' p l); simpl; lia. Qed.

  (* An extensible declaration still works *)
  Equations plen'@{u +} {A : Type@{u}} (l : list A) : nat :=
  plen' nil := 0;
  plen' (cons x xs) := S (plen' xs).

  Check plen'@{Set}.
End Polymorphic.

Module Monomorphic.
  Unset Universe Polymorphism.

  Equations mlen@{u} {A : Type@{u}} (l : list A) : nat :=
  mlen nil := 0;
  mlen (cons x xs) := S (mlen xs).

  Lemma mlen_length (A : Type@{mlen.u}) (l : list A) : mlen l = length l.
  Proof. funelim (mlen l); simpl; congruence. Qed.

  Equations mfilter@{u} {A : Type@{u}} (p : A -> bool) (l : list A) : list A :=
  mfilter p nil := nil;
  mfilter p (cons x xs) with p x := {
    | true => x :: mfilter p xs
    | false => mfilter p xs }.

  Lemma mfilter_length (A : Type@{mfilter.u}) (p : A -> bool) l :
    length (mfilter p l) <= length l.
  Proof. funelim (mfilter p l); simpl; lia. Qed.

  Equations mwlen@{u} (l : Polymorphic.ulist@{u} nat) : nat
    by wf (Polymorphic.ulength l) lt :=
  mwlen Polymorphic.unil := 0;
  mwlen (Polymorphic.ucons x xs) := S (mwlen xs).

  Lemma mwlen_length l : mwlen l = Polymorphic.ulength l.
  Proof. funelim (mwlen l); simp ulength; congruence. Qed.
End Monomorphic.
