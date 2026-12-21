/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.BlockedClauses

/-!
# Tests for blocked clauses and blocked clause elimination

In `{x₀ ∨ x₁, ¬x₀ ∨ ¬x₁}` the clause `x₀ ∨ x₁` is blocked by `x₀`, since its only resolvent
upon `x₀` is the tautology `x₁ ∨ ¬x₁`; removing it keeps the set satisfiable.
-/

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.CNF.Blocked

namespace CSLibExtTest.AutomatedReasoning.BlockedClausesTests

/-- The two clauses `x₀ ∨ x₁` and `¬x₀ ∨ ¬x₁`. -/
def F : Set CNFClause := {[(0, true), (1, true)], [(0, false), (1, false)]}

example : IsBlockedBy F [(0, true), (1, true)] (0, true) := by
  refine ⟨by simp, fun D hD hmem => ?_⟩
  rcases hD with rfl | rfl
  · simp at hmem
  · exact ⟨1, by decide, by decide⟩

example (h : IsBlocked F [(0, true), (1, true)]) :
    Satisfiable F ↔ Satisfiable (F \ {[(0, true), (1, true)]}) :=
  blockedClauseElimination.1 F _ (by simp [F]) h

end CSLibExtTest.AutomatedReasoning.BlockedClausesTests
