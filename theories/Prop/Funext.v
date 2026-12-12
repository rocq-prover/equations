(**********************************************************************)
(* Equations                                                          *)
(* Copyright (c) 2009-2020 Matthieu Sozeau <matthieu.sozeau@inria.fr> *)
(**********************************************************************)
(* This file is distributed under the terms of the                    *)
(* GNU Lesser General Public License Version 2.1                      *)
(**********************************************************************)

From Corelib Require Import Relation_Definitions.
Set Warnings "-notation-overridden".
From Equations Require Import Init.
From Equations.Prop Require Import Logic.

(** Functional extensionality, as used internally by Equations (e.g. to prove the
    unfolding lemmas of well-founded definitions). This module is deliberately not
    named [FunctionalExtensionality], so that it does not shadow the short name of
    [Stdlib.Logic.FunctionalExtensionality] in developments that load both. *)

Section FunExt.
  Context (A : Type) (B : A -> Type).

  Definition functional_extensionality :=
    forall (f g : forall x, B x), (forall x, f x = g x) -> f = g.

End FunExt.

Axiom funext : forall A B, functional_extensionality A B.

Ltac extensionality x := eapply funext; intros x.