(**********************************************************************)
(* Equations                                                          *)
(* Copyright (c) 2009-2021 Matthieu Sozeau <matthieu.sozeau@inria.fr> *)
(**********************************************************************)
(* This file is distributed under the terms of the                    *)
(* GNU Lesser General Public License Version 2.1                      *)
(**********************************************************************)

(** Interaction holes.

    A hole is written [?] (or [?[h]] to name it) in a right-hand side, or
    [{! e !}] for a hole with a candidate term [e]. The candidate is not part
    of the definition, but it is checked against the goal of the hole, to
    offer to replace the hole by [e] (give) or by [e] applied to new holes
    (refine). A right-hand side [by tac] is a hole filled by running the
    tactic [tac] on its goal, and [by { tac1. ... tacn. }] by running a
    script, reporting the proof state after each step at its location for
    IDEs: the goals left are reported as holes.
    Holes left unsolved by elaboration do not prevent the definition from
    being declared: each is reported by an [equations-hole] warning showing
    its context and goal, and is then filled with an axiom [f_hole : forall
    {A}, A] declared for the function [f] (see [Splitting.fill_holes]). The warning carries quickfixes
    (e.g. case splits) that IDEs offer as code actions.

    This module only holds the information gathered during parsing and
    elaboration that is needed to compute them. *)


type clause_pats =
  | SignPats of Constrexpr.constr_expr
  | RefinePats of Constrexpr.constr_expr list

type clause_info = {
  clause_loc : Loc.t option;
  (** The whole equation, starting at its [|] for [RefinePats]. *)
  clause_pats : clause_pats;
  (** The patterns as written by the user. *)
}

(** Clauses whose right-hand side is a hole, indexed by the hole's location. *)
let clauses : (Loc.t, clause_info) Hashtbl.t = Hashtbl.create 17

(** All the equations, indexed by the location of their patterns (the
    location of the corresponding [Pre_clause]), e.g. to insert missing
    clauses after them. *)
let equations : (Loc.t, clause_info) Hashtbl.t = Hashtbl.create 17

let register_equation ~pats_loc ?loc pats =
  Hashtbl.replace equations pats_loc { clause_loc = loc; clause_pats = pats }

let find_equation loc = Hashtbl.find_opt equations loc

(** Definitions written without clauses ([f : T := .]), indexed by the
    location of their name, with the location of their header up to [:=]:
    the quickfix for their missing clauses adds a first clause after it.
    This is filled during parsing, so it is not reset with the other
    tables. *)
let without_body : (Loc.t, Loc.t) Hashtbl.t = Hashtbl.create 17

let register_body ?name_loc ~header_loc written =
  match name_loc with
  | None -> ()
  | Some l -> if written then Hashtbl.remove without_body l else Hashtbl.replace without_body l header_loc

let find_without_body loc = Hashtbl.find_opt without_body loc

(** Quickfixes computed during elaboration, indexed by the hole's location:
    case splits, and give or refine for holes with a candidate. *)
let split_quickfixes : (Loc.t, Quickfix.t list) Hashtbl.t = Hashtbl.create 17
let candidate_quickfixes : (Loc.t, Quickfix.t list) Hashtbl.t = Hashtbl.create 17

(** What we know about the candidate of a hole, for the warning. *)
let candidate_info : (Loc.t, Pp.t) Hashtbl.t = Hashtbl.create 17

(** The tactic of a hole [by tac] or [by { tac1. ... tacn. }] *)
type by_tactic =
  | ByTactic of Ltac_plugin.Tacexpr.raw_tactic_expr
  | ByScript of {
      open_loc : Loc.t option; (** The opening brace *)
      steps : (Loc.t option * Ltac_plugin.Tacexpr.raw_tactic_expr) list; (** Located steps *)
      close_loc : Loc.t option; (** The closing brace *)
    }

(** The tactics of holes, indexed by the hole's location. *)
let tactics : (Loc.t, by_tactic) Hashtbl.t = Hashtbl.create 17

let reset () =
  Hashtbl.reset clauses;
  Hashtbl.reset equations;
  Hashtbl.reset split_quickfixes;
  Hashtbl.reset candidate_quickfixes;
  Hashtbl.reset candidate_info;
  Hashtbl.reset tactics

let hole_expr ?loc () =
  CAst.make ?loc (Constrexpr.CHole (Some (Glob_term.GNamedHole (true, Names.Id.of_string "hole"))))

(** [{! e !}] is represented as [let equations_candidate := e in ?], so that
    [e] is seen by the syntactic checks (e.g. whether the definition is
    recursive). Equations removes the candidate before elaboration, see
    [extract_candidates]. *)
let candidate_id = Names.Id.of_string "equations_candidate"

let candidate_hole ~loc e =
  CAst.make ~loc (Constrexpr.CLetIn (CAst.make ~loc (Names.Name candidate_id), e, None, hole_expr ~loc ()))

(** [by tac] is represented as [let equations_by := tac in ?], where [tac] is
    a generic argument of tag [wit_equations_by], which is removed before
    elaboration, like candidates. *)
let by_id = Names.Id.of_string "equations_by"

let wit_equations_by : (by_tactic, Util.Empty.t) GenConstr.tag =
  GenConstr.create "equations_by"

let () =
  Genintern.register_intern_constr wit_equations_by
    (fun ?loc _ _ ->
       CErrors.user_err ?loc
         (Pp.str "Terms \"by tac\" are only allowed in the clauses of Equations definitions."))

let by_hole ~loc tac =
  let tac = CAst.make ~loc (Constrexpr.CGenarg (GenConstr.Raw (wit_equations_by, tac))) in
  CAst.make ~loc (Constrexpr.CLetIn (CAst.make ~loc (Names.Name by_id), tac, None, hole_expr ~loc ()))

type hole_content =
  | Candidate of Constrexpr.constr_expr
  | Tactic of by_tactic

(** A hole with a candidate or a tactic, and the plain hole *)
let dest_marked_hole (c : Constrexpr.constr_expr) =
  match c.CAst.v with
  | Constrexpr.CLetIn ({ CAst.v = Names.Name id; _ }, e, None, body)
    when Names.Id.equal id candidate_id -> Some (Candidate e, body)
  | Constrexpr.CLetIn ({ CAst.v = Names.Name id; _ },
                       { CAst.v = Constrexpr.CGenarg (GenConstr.Raw (tag, tac)); _ }, None, body)
    when Names.Id.equal id by_id ->
    (match GenConstr.eq tag wit_equations_by with
     | Some Util.Refl -> Some (Tactic tac, body)
     | None -> None)
  | _ -> None

let rec is_hole (c : Constrexpr.constr_expr) =
  match c.CAst.v with
  | Constrexpr.CHole (Some (Glob_term.GNamedHole _)) -> true
  | _ -> match dest_marked_hole c with Some (_, body) -> is_hole body | None -> false

(** Replace the holes with candidates or tactics by plain holes, returning
    the candidates and recording the tactics, indexed by the location of
    their hole. *)
let extract_candidates c =
  let cands = ref [] in
  let rec aux c =
    match dest_marked_hole c with
    | Some (content, body) ->
      Option.iter (fun loc ->
          match content with
          | Candidate e -> cands := (loc, e) :: !cands
          | Tactic tac -> if not (Hashtbl.mem tactics loc) then Hashtbl.add tactics loc tac)
        body.CAst.loc;
      body
    | None -> Constrexpr_ops.map_constr_expr_with_binders (fun _ () -> ()) (fun () c -> aux c) () c
  in
  let c = aux c in
  c, List.rev !cands

let register_clause ?loc pats (c : Constrexpr.constr_expr) =
  match c.CAst.loc with
  | Some hloc when is_hole c ->
    Hashtbl.replace clauses hloc { clause_loc = loc; clause_pats = pats }
  | _ -> ()

let find_clause loc = Hashtbl.find_opt clauses loc

let add_first tbl loc v =
  if not (Hashtbl.mem tbl loc) then Hashtbl.add tbl loc v

let add_split_quickfixes = add_first split_quickfixes
let add_candidate_quickfixes = add_first candidate_quickfixes
let add_candidate_info = add_first candidate_info

let quickfixes loc =
  let get tbl = Option.default [] (Hashtbl.find_opt tbl loc) in
  get candidate_quickfixes @ get split_quickfixes

