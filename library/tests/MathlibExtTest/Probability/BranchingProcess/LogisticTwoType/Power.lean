/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Power

/-! Check the past weight at one time and the unweighted unit-interval bound. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example (R : Regime) (K : ℕ) (s : ℝ) : R.PastWeight K s (R.localized K s) :=
  Regime.pastWeight_of_finite (r := fun _ : Unit => s) (G := fun z => z ())
    (fun _ => le_rfl) (fun _ h => h ())

example (R : Regime) : ∃ C : ℝ, ∀ᶠ K in atTop,
    (∫ ω, (R.localized K 1 ω - R.localized K 0 ω) ^ 4 ∂R.inputs K) ≤ C := by
  obtain ⟨C, _, _, h⟩ := R.increment_moments
  refine ⟨C + 1, ?_⟩
  filter_upwards [h 1 zero_lt_one] with K hk
  simpa using hk 0 1 le_rfl zero_le_one

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
