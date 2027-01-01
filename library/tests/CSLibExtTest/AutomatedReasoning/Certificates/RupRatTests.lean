/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.Certificates.RupRat
import CSLibExt.Logics.Propositional.CNF.RestrictionCons

/-!
# Tests for RUP, pivoted RAT and LRAT steps

The conflict witnesses follow concrete unit-propagation traces. The negative examples use
models or an explicit formula on which unit propagation cannot start. The LRAT steps are checked
by evaluation.
-/

open Cslib.Algorithms.SAT.UnitPropagation
open Cslib.Logic.LegacyPL

-- Restriction removes both polarities of the assigned variable and retains the other order.
example : CNFClause.restrict (0, true) [(2, false), (0, true), (1, true), (0, false)] =
    [(2, false), (1, true)] := by
  simp

-- Opposing units refute the formula even when the proposed clause is empty.
example : CNF.IsRUP [[(0, true)], [(0, false)]] [] := by
  apply CNF.isRUP_iff_upConflict.mpr
  refine .step _ (0, true) (by decide) (.empty _ ?_)
  simp

-- Deduplication leaves x and ¬x ∨ y. Propagating x yields y; the assumption ¬y closes it.
example : CNF.IsRUP [[(0, true), (0, true)], [(0, false), (1, true), (1, true)]] [(1, true)] := by
  apply CNF.isRUP_iff_upConflict.mpr
  refine .step _ (0, true) (by decide) ?_
  simp
  refine .step _ (1, true) (by decide) (.empty _ ?_)
  simp

-- An empty input clause already constitutes a conflict, without any propagation steps.
example : CNF.IsRUP [[]] [] :=
  CNF.isRUP_iff_upConflict.mpr (.empty _ (by decide))

-- A fresh positive literal is not RUP over an empty formula; its negation has a model.
example : ¬CNF.IsRUP [] [(0, true)] := by
  intro h
  have hconflict : UPConflict [[(0, false)]] := CNF.isRUP_iff_upConflict.mp h
  exact upConflict_unsat hconflict ⟨fun _ ↦ false, by simp⟩

-- The four binary clauses forbid the four possible assignments to x and y. The formula is
-- unsatisfiable, but the empty clause is not RUP: there is neither a unit nor an empty clause.
example : let F : CNF := [[(0, true), (1, true)], [(0, true), (1, false)],
      [(0, false), (1, true)], [(0, false), (1, false)]]
    ¬CNFSat F ∧ ¬F.IsRUP [] := by
  dsimp only
  constructor
  · rw [cnfSat_iff_exists_satisfies]
    rintro ⟨v, hv⟩
    simp only [CNF.satisfies_cons, CNFClause.satisfies_cons, CNFLiteral.satisfies_def,
      CNFClause.satisfies_nil, or_false, CNF.satisfies_nil, and_true] at hv
    cases hx : v 0 <;> cases hy : v 1 <;> simp_all
  · intro h
    have hc := CNF.isRUP_iff_upConflict.mp h
    simp at hc
    cases hc with
    | empty _ hempty => simp at hempty
    | step _ l hl _ => simp at hl

private theorem rup_of_unit_one {F : CNF} {C : CNFClause}
    (hF : [(1, true)] ∈ F) (hC : (1, true) ∈ C) : F.IsRUP C := by
  apply CNF.isRUP_iff_upConflict.mpr
  refine .step _ (1, true) (List.mem_append_left _ (List.mem_map.mpr
    ⟨[(1, true)], hF, by simp⟩)) (.empty _ ?_)
  exact CNF.mem_restrict_iff.mpr ⟨[(1, false)], List.mem_append_right _
    (List.mem_map.mpr ⟨(1, true), hC, rfl⟩), by decide, by simp⟩

-- The complementary clause ¬x ∨ y resolves with x to give y, which is already a unit.
example : CNF.IsRAT [[(0, false), (1, true)], [(1, true)]] [(0, true)] (0, true) := by
  apply CNF.isRAT_iff_resolvent.mpr
  refine ⟨by decide, fun D hD hbar ↦ ?_⟩
  rcases List.mem_cons.mp hD with rfl | hD
  · exact rup_of_unit_one (by decide) (by simp [CNFClause.mem_resolvent])
  · have heq : D = [(1, true)] := List.mem_singleton.mp hD
    subst D
    simp at hbar

-- For a negative pivot the complementary clause x ∨ y is the positive parent.
example : CNF.IsRAT [[(0, true), (1, true)], [(1, true)]] [(0, false)] (0, false) := by
  apply CNF.isRAT_iff_resolvent.mpr
  refine ⟨by decide, fun D hD hbar ↦ ?_⟩
  rcases List.mem_cons.mp hD with rfl | hD
  · exact rup_of_unit_one (by decide) (by simp [CNFClause.mem_resolvent])
  · have heq : D = [(1, true)] := List.mem_singleton.mp hD
    subst D
    simp at hbar

-- Resolving x with ¬x, or vice versa, yields the empty clause. In each case the input
-- singleton formula has a model, so a propagation conflict is impossible.
example (b : Bool) : ¬CNF.IsRAT [[(0, !b)]] [(0, b)] (0, b) := by
  intro h
  have hr := (CNF.isRAT_iff_resolvent.mp h).2 [(0, !b)] (by simp) (by simp)
  have heq : (if b then CNFClause.resolvent 0 [(0, b)] [(0, !b)]
      else CNFClause.resolvent 0 [(0, !b)] [(0, b)]) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l
    cases b <;> simp [CNFClause.mem_resolvent]
  have hr₀ : CNF.IsRUP [[(0, !b)]] [] := by
    simpa only [Prod.fst, Prod.snd, heq] using hr
  have hc : UPConflict [[(0, !b)]] := CNF.isRUP_iff_upConflict.mp hr₀
  exact upConflict_unsat hc ⟨fun _ ↦ !b, CNF.satisfies_cons.mpr
    ⟨CNFClause.satisfies_cons.mpr (Or.inl (CNFLiteral.satisfies_def.mpr rfl)),
      CNF.satisfies_nil _⟩⟩

-- Even if the obligation over formula clauses is vacuous, the pivot must belong to C.
example : CNF.IsRAT [] [(0, true)] (0, true) ∧ ¬CNF.IsRAT [] [] (0, true) := by
  constructor
  · exact CNF.isRAT_iff_resolvent.mpr ⟨by decide, fun _ hD ↦ (List.not_mem_nil hD).elim⟩
  · exact fun h ↦ List.not_mem_nil (CNF.isRAT_iff_resolvent.mp h).1

-- For C = x and D = ¬x ∨ y the resolvent is y and the checker tests x ∨ y.
-- The existing unit y gives a conflict with the negation of either clause independently.
example : let F : CNF := [[(0, false), (1, true)], [(1, true)]]
    F.IsRUP (CNFClause.resolvent 0 [(0, true)] [(0, false), (1, true)]) ∧
      F.IsRUP [(0, true), (1, true)] := by
  exact ⟨rup_of_unit_one (by decide) (by simp [CNFClause.mem_resolvent]),
    rup_of_unit_one (by decide) (by decide)⟩

-- Client: assemble a RAT proof from a checker-style obligation retaining x.
example : CNF.IsRAT [[(0, false), (1, true)], [(1, true)]] [(0, true)] (0, true) := by
  apply CNF.isRAT_iff_checker.mpr
  refine ⟨by decide, fun D hD hbar ↦ ?_⟩
  rcases List.mem_cons.mp hD with rfl | hD
  · exact rup_of_unit_one (by decide) (by simp)
  · have heq : D = [(1, true)] := List.mem_singleton.mp hD
    subst D
    simp at hbar

-- The units x and ¬x each have a model, but not the same models.
example : CNF.SatEquivalent [[(0, true)]] [[(0, false)]] ∧
    ¬CNF.LogicallyEquivalent [[(0, true)]] [[(0, false)]] := by
  constructor
  · apply CNF.satEquivalent_iff.mpr
    exact ⟨fun _ ↦ cnfSat_iff_exists_satisfies.mpr ⟨fun _ ↦ false, by simp⟩,
      fun _ ↦ cnfSat_iff_exists_satisfies.mpr ⟨fun _ ↦ true, by simp⟩⟩
  · intro h
    have htrue : CNF.Satisfies (fun _ ↦ true) [[(0, true)]] := by simp
    have hfalse := (CNF.logicallyEquivalent_iff.mp h _).mp htrue
    simp at hfalse

-- Repeating a clause does not change its models; both unsatisfiable inputs also agree on sat.
example : CNF.LogicallyEquivalent [[(0, true)], [(0, true)]] [[(0, true)]] ∧
    CNF.SatEquivalent [[(0, true)], []] [[]] := by
  constructor
  · exact CNF.logicallyEquivalent_iff.mpr (by intro v; simp)
  · apply CNF.satEquivalent_iff.mpr
    simp [cnfSat_iff_exists_satisfies]

section LRAT

open CNF.LRAT

-- Clauses 1 to 4 forbid the four assignments to x and y.
private def fourClauses : ClauseMap :=
  [⟨1, [(0, true), (1, true)]⟩, ⟨2, [(0, true), (1, false)]⟩,
    ⟨3, [(0, false), (1, true)]⟩, ⟨4, [(0, false), (1, false)]⟩].toAList

-- The clause x follows by hints: clause 1 forces y, then clause 2 is falsified.
example : checkAddition fourClauses [(0, true)] [1, 2] [] = .byHints := by decide

-- The hints alone matter: stopping after clause 1 leaves the groups, and none is given.
example : checkAddition fourClauses [(0, true)] [1] [] = .rejected := by decide

-- A hint is rejected if its clause has two literals outside the list, or if it names no clause.
example : checkAddition fourClauses [] [1] [] = .rejected ∧
    checkAddition fourClauses [(0, true)] [9] [] = .rejected := by decide

-- Repeated literals of a hinted clause count once.
example : followHints [⟨1, [(0, true), (0, true)]⟩].toAList [1] [] = .extended [(0, false)] := by
  decide

-- The empty clause has no pivot, so it is rejected once the positive hints run out.
example : checkAddition ∅ [] [] [] = .rejected := by decide

-- The pivot is ¬x. Clause 1 contains x and needs a group, whose hint is the unit y in clause 2.
private def twoClauses : ClauseMap := [⟨1, [(0, true), (1, true)]⟩, ⟨2, [(1, true)]⟩].toAList

example : checkAddition twoClauses [(0, false)] [] [(1, [2])] = .byGroups (0, false) ∧
    checkAddition twoClauses [(0, false)] [] [(2, [2])] = .rejected ∧
    checkAddition twoClauses [(0, false)] [] [(1, [])] = .rejected := by decide

-- Clause 1 shares y and ¬y with the new clause, so it needs no group.
example : checkAddition [⟨1, [(0, false), (1, true)]⟩].toAList [(0, true), (1, false)] [] [] =
    .byGroups (0, true) := by decide

-- The pair x, ¬x on the pivot is no reason to skip a clause.
example : ¬GroupsAccept [⟨1, [(0, true), (0, false)]⟩].toAList [(0, true), (0, false)]
    (0, true) [] := by decide

-- Deletion ignores unused identifiers; addition under a used identifier replaces the clause.
example : (applyStep fourClauses (.delete [2, 9, 3])).map clauses =
      some [[(0, true), (1, true)], [(0, false), (1, false)]] ∧
    (applyStep twoClauses (.add 1 [(0, false)] [] [(1, [2])])).map clauses =
      some [[(0, false)], [(1, true)]] ∧
    applyStep twoClauses (.add 3 [(0, false)] [] []) = none := by decide

-- Under a new identifier the clause is put in front of the formula.
example : clauses (fourClauses.insert 5 [(0, true)]) = [(0, true)] :: clauses fourClauses :=
  clauses_insert_of_notMem (by decide)

-- Client: two accepted additions, x and then the empty clause, refute the four clauses.
example : ¬CNFSat (clauses fourClauses) := by
  intro h
  have h₁ := step_certifies.1 fourClauses (fourClauses.insert 5 [(0, true)])
    (.add 5 [(0, true)] [1, 2] []) (ite_eq_right (by decide)) h
  have h₂ := (step_certifies.2.1 (fourClauses.insert 5 [(0, true)]) [] [5, 3, 4] []
    (by decide)).2.1
  obtain ⟨v, hv⟩ := cnfSat_iff_exists_satisfies.mp h₁
  exact (CNFClause.satisfies_nil v).mp (h₂ v hv)

-- Client: a clause accepted by its groups is RAT on its first literal.
example : (clauses twoClauses).IsRAT [(0, false)] (0, false) :=
  (step_certifies.2.2.1 twoClauses [(0, false)] [] [(1, [2])] (0, false) (by decide)).2.1

end LRAT
