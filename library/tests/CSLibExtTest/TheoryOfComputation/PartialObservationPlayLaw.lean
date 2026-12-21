/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.PartialObservationPlayLaw
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for `CSLibExt.TheoryOfComputation.PartialObservationPlayLaw`

A game with the states `false` and `true`, in which player 1's action is the next state and
player 2 has one action. Under `playLaw`, with player 1 choosing uniformly at random:
* from `false`, the cylinder of the prefix that moves to `true` has probability `1/2`;
* from `false`, the cylinder of the prefix of length `0` at `true` has probability `0`;
* from `true`, the cylinder of the prefix of length `0` at `true` has probability `1`.
Every play law of the game is `playLaw`.
-/

namespace CSLibExtTest.TheoryOfComputation.PartialObservationPlayLaw

open MeasureTheory Cslib.PartialObservationStochasticGamesWanted
open scoped ENNReal

/-- The test game: the states and player 1's actions are booleans, player 1's action is the next
state, player 2 has one action, and both players observe the state. -/
noncomputable abbrev G₀ : Game where
  State := Bool
  Action₁ := Bool
  Action₂ := Unit
  finiteState := inferInstance
  finiteAction₁ := inferInstance
  finiteAction₂ := inferInstance
  transition _ a _ := PMF.pure a
  rational _ a _ t := by
    by_cases h : t = a
    · exact ⟨1, by simp [h, ← ENNReal.coe_nnratCast]⟩
    · exact ⟨0, by simp [h, ← ENNReal.coe_nnratCast]⟩
  observation₁ := ⊥
  observation₂ := ⊥

/-- Player 1 chooses uniformly at random. -/
noncomputable def σ₀ : Strategy G₀ G₀.Action₁ := fun _ _ =>
  (PMF.ofFintype (fun _ : Bool => (2 : ℝ≥0∞)⁻¹)
    (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two) : PMF Bool)

/-- Player 2's only strategy. -/
noncomputable def π₀ : Strategy G₀ G₀.Action₂ := fun _ _ => PMF.pure ()

/-- The prefix that moves from `false` to `true`. -/
noncomputable def h₁ : History G₀ 1 where
  states := ![false, true]
  actions₁ := ![true]
  actions₂ := ![()]
  legal j := by
    fin_cases j
    change 0 < (PMF.pure true : PMF Bool) true
    simp

/-- The prefix of length `0` at `true`. -/
def h₂ : History G₀ 0 where
  states _ := true
  actions₁ := Fin.elim0
  actions₂ := Fin.elim0
  legal j := j.elim0

/-- From `false`, the prefix that moves to `true` has probability `1/2`. -/
example : ((playLaw G₀).law false σ₀ π₀ : Measure (Play G₀)) (cylinder h₁) = 2⁻¹ := by
  refine ((playLaw G₀).cylinder_law _ _ _ _ _).trans ?_
  simp [historyProbability, h₁, σ₀, π₀, G₀]

/-- From `false`, the prefix of length `0` at `true` has probability `0`. -/
example : ((playLaw G₀).law false σ₀ π₀ : Measure (Play G₀)) (cylinder h₂) = 0 := by
  refine ((playLaw G₀).cylinder_law _ _ _ _ _).trans ?_
  simp [historyProbability, h₂]

/-- From `true`, the prefix of length `0` at `true` has probability `1`. -/
example : ((playLaw G₀).law true σ₀ π₀ : Measure (Play G₀)) (cylinder h₂) = 1 := by
  refine ((playLaw G₀).cylinder_law _ _ _ _ _).trans ?_
  simp [historyProbability, h₂]

/-- Every play law of the test game is `playLaw G₀`. -/
example (M : PlayLaw G₀) : M.law = (playLaw G₀).law :=
  M.law_eq (playLaw G₀)

end CSLibExtTest.TheoryOfComputation.PartialObservationPlayLaw
