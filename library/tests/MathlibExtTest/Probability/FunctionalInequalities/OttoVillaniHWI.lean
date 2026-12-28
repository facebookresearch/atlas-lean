/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FunctionalInequalities.OttoVillaniHWI

open MeasureTheory InformationTheory
open scoped ENNReal ContDiff
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (wasserstein)
open MathlibExt.Probability.OttoVillaniWanted (klDiv_le_wasserstein_mul_sqrt_fisher)

namespace MathlibExtTest.Probability.FunctionalInequalities.OttoVillaniHWI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {V f : E → ℝ}
    (hV : ContDiff ℝ ∞ V) (hc : ConvexOn ℝ Set.univ V) (μ : ProbabilityMeasure E)
    (hμ : (μ : Measure E) = volume.withDensity fun x => ENNReal.ofReal (Real.exp (-V x)))
    (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (hn : ∫ x, f x ∂(μ : Measure E) = 1)
    (ν : ProbabilityMeasure E)
    (hν : (ν : Measure E) = (μ : Measure E).withDensity fun x => ENNReal.ofReal (f x))

include hV hc hμ hf hp hn hν in
/-- Finite distance and finite Fisher information preclude infinite entropy. -/
example (hW : wasserstein 2 ν μ < ⊤)
    (hI : (∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x) ∂(μ : Measure E)) < ⊤) :
    klDiv (ν : Measure E) (μ : Measure E) < ⊤ := by
  apply (klDiv_le_wasserstein_mul_sqrt_fisher hV hc μ hμ hf hp hn ν hν).trans_lt
  exact ENNReal.mul_lt_top hW (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hI.ne)

include hV hc hμ hf hp hn hν in
/-- Zero Fisher information identifies the two measures, without a moment hypothesis. -/
example (hI : (∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x) ∂(μ : Measure E)) = 0) :
    ν = μ := by
  have h := klDiv_le_wasserstein_mul_sqrt_fisher hV hc μ hμ hf hp hn ν hν
  rw [hI, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_zero] at h
  have he : (ν : Measure E) = (μ : Measure E) := klDiv_eq_zero_iff.mp (le_zero_iff.mp h)
  exact Subtype.ext he

include hV hc hμ hf hp hn hν in
/-- Unit distance and Fisher information at most four give entropy at most two. -/
example (hW : wasserstein 2 ν μ ≤ 1)
    (hI : (∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x) ∂(μ : Measure E)) ≤ 2 ^ 2) :
    klDiv (ν : Measure E) (μ : Measure E) ≤ 2 := by
  calc klDiv (ν : Measure E) (μ : Measure E) ≤ _ :=
        klDiv_le_wasserstein_mul_sqrt_fisher hV hc μ hμ hf hp hn ν hν
    _ ≤ 1 * ((2 : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) :=
      mul_le_mul' hW (ENNReal.rpow_le_rpow hI (by norm_num))
    _ = 2 := by rw [one_mul, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num

end MathlibExtTest.Probability.FunctionalInequalities.OttoVillaniHWI
