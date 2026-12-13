(** [funelim] needs the motives of the other functions of the eliminator,
    e.g. its where functions: it cannot infer them, and says so (it used to
    loop) *)
From Stdlib Require Import List.
Import ListNotations.
From Equations.Prop Require Import Equations.
From Ltac2 Require Import Ltac2.
Set Default Proof Mode "Classic".

(** [fails_with msg t]: [t] fails with a message containing [msg], up to
    whitespace (the failures of Ltac1 tactics are wrapped in other text) *)
Ltac2 squeeze (s : string) : string :=
  let n := String.length s in
  let is_space c := List.mem Int.equal (Char.to_int c) [32; 9; 10; 13] in
  let rec go i acc space :=
    if Int.equal i n then acc else
      let c := String.get s i in
      if is_space c then go (Int.add i 1) acc true
      else
        let acc := if Bool.and space (Bool.neg (String.is_empty acc))
                   then String.app acc " " else acc in
        go (Int.add i 1) (String.app acc (String.make 1 c)) false
  in go 0 "" false.

Ltac2 contains (s : string) (sub : string) : bool :=
  let n := String.length s in
  let m := String.length sub in
  let rec go i :=
    if Int.gt (Int.add i m) n then false
    else if String.equal (String.sub s i m) sub then true
    else go (Int.add i 1)
  in go 0.

Ltac2 fails_with (expected : string) (t : unit -> unit) :=
  match Control.case t with
  | Val _ => Control.throw (Tactic_failure (Some (Message.of_string "The tactic has not failed")))
  | Err e =>
    let msg := squeeze (Message.to_string (Message.of_exn e)) in
    if contains msg (squeeze expected) then ()
    else Control.throw (Tactic_failure (Some (Message.concat (Message.of_string "Unexpected message: ")
                                                (Message.of_string msg))))
  end.

(** A where function: its motive is needed *)
Equations rev0 (l : list nat) : list nat :=
  rev0 l := go l []
  where go (l acc : list nat) : list nat by struct l :=
    go [] acc := acc;
    go (x :: xs) acc := go xs (x :: acc).

Lemma rev0_spec l : rev0 l = List.rev l.
Proof.
  ltac2:(fails_with
    "funelim: the eliminator of rev0 also needs motives for other functions
     (e.g. its where functions), which cannot be inferred: apply the
     eliminator directly, giving them"
    (fun () => ltac1:(funelim (rev0 l)))).
  (* The eliminator, with the motive of [go] *)
  apply (rev0_elim (fun l r => r = List.rev l) (fun _ xs acc r => r = List.rev xs ++ acc)); intros.
  - now rewrite app_nil_r in H.
  - reflexivity.
  - simpl. now rewrite <- app_assoc.
Qed.
