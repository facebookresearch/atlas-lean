/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.DefiniteStableModel

/-!
# Tests for the unique stable model of a definite program

These examples use
`Cslib.LogicProgramming.DefiniteStableModelWanted.unique_stableModel_eq_leastModel` on small
definite programs: the stable model exists, any two stable models coincide, and the stable model
is the least Herbrand model of the definite clauses.

## Test programs

- `CSLibExtTest.Logic.DefiniteStableModel.chainProgram` has the fact `0`, the rule `1 ← 0` and the
  rule `2 ← 3`, whose body atom is never derived.
- `CSLibExtTest.Logic.DefiniteStableModel.selfLoopProgram` has the single rule `0 ← 0`.
-/

namespace CSLibExtTest.Logic.DefiniteStableModel

open Cslib.LogicProgramming
open MetaMathlibExt.Complexity.NPComplete.StableModelExistence
open Cslib.LogicProgramming.DefiniteStableModelWanted

private def chainProgram : NormalProgram ℕ :=
  {GroundRule.ofLists 0 [] [], GroundRule.ofLists 1 [0] [], GroundRule.ofLists 2 [3] []}

private def selfLoopProgram : NormalProgram ℕ :=
  {GroundRule.ofLists 0 [0] []}

private theorem chainProgram_isDefinite : chainProgram.IsDefinite := by
  intro r hr
  simp only [chainProgram, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl <;> simp [GroundRule.IsDefinite]

private theorem selfLoopProgram_isDefinite : selfLoopProgram.IsDefinite := by
  intro r hr
  simp only [selfLoopProgram, Finset.mem_singleton] at hr
  subst hr
  simp [GroundRule.IsDefinite]

/- The chain program has a stable model. -/
example : StableModelExistenceFeasible chainProgram.toStableModelInstance :=
  ⟨_, (unique_stableModel_eq_leastModel chainProgram chainProgram_isDefinite).1⟩

/- Any two stable models of the chain program coincide. -/
example (N N' : Finset ℕ) (hN : IsStableModel chainProgram.toStableModelInstance N)
    (hN' : IsStableModel chainProgram.toStableModelInstance N') : N = N' :=
  ((unique_stableModel_eq_leastModel chainProgram chainProgram_isDefinite).2.1 N hN).trans
    ((unique_stableModel_eq_leastModel chainProgram chainProgram_isDefinite).2.1 N' hN').symm

/- A stable model of the chain program is its least Herbrand model. -/
example (N : Finset ℕ) (hN : IsStableModel chainProgram.toStableModelInstance N) :
    (N : Set ℕ) = leastModel chainProgram.toDefiniteClauses := by
  have h := unique_stableModel_eq_leastModel chainProgram chainProgram_isDefinite
  rw [h.2.1 N hN]
  exact h.2.2

/- The self-loop program has exactly one stable model. -/
example : ∃! N : Finset ℕ, IsStableModel selfLoopProgram.toStableModelInstance N := by
  have h := unique_stableModel_eq_leastModel selfLoopProgram selfLoopProgram_isDefinite
  exact ⟨_, h.1, h.2.1⟩

end CSLibExtTest.Logic.DefiniteStableModel
