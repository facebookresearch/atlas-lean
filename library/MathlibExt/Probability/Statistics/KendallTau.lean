/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Sign
public import MathlibExt.Probability.Statistics.UStatistic

/-!
# Kendall tau-a

The kernel scores concordant pairs as `1`, discordant pairs as `-1`, and ties in either
coordinate as `0`. Ties are included in the denominator of the degree-two U-statistic.
No continuity, Gaussian law, or model for the marginals is required.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace ProbabilityTheory

/-- The symmetric sign-product kernel on two bivariate observations. -/
def kendallTauKernel (x : Fin 2 → ℝ × ℝ) : ℝ :=
  Real.sign ((x 0).1 - (x 1).1) * Real.sign ((x 0).2 - (x 1).2)

/-- The integral of the sign-product kernel against the product of `ν` with itself.
For a probability measure `ν` this is population Kendall tau-a: the expectation for two
independent draws from `ν`. No normalization is performed for a general measure. -/
def kendallTau (ν : Measure (ℝ × ℝ)) : ℝ := ∫ x, kendallTauKernel x ∂(Measure.pi fun _ => ν)

/-- Unbiasedness of the sample tau-a for `n ≥ 2`. The degree-two U-statistic averages over
ordered distinct indices, equivalently twice the sum over `i < j` divided by `n(n-1)`. -/
theorem integral_sampleKendallTau {n : ℕ} (hn : 2 ≤ n) (ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ν] :
    ∫ x, uStatistic kendallTauKernel x ∂(Measure.pi fun _ : Fin n => ν) = kendallTau ν := by
  apply integral_uStatistic hn
  have ms : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)
  apply Integrable.of_bound (C := 1)
  · apply Measurable.aestronglyMeasurable
    exact (ms.comp (((measurable_pi_apply 0).fst).sub (measurable_pi_apply 1).fst)).mul
      (ms.comp (((measurable_pi_apply 0).snd).sub (measurable_pi_apply 1).snd))
  · apply Filter.Eventually.of_forall
    intro x
    unfold kendallTauKernel
    rcases Real.sign_apply_eq ((x 0).1 - (x 1).1) with h | h | h <;>
      rcases Real.sign_apply_eq ((x 0).2 - (x 1).2) with g | g | g <;> simp [h, g]

end ProbabilityTheory
