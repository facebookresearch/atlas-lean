/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseenConstantXiaoLi2026UnverifiedUpperBoundHolds
import Mathlib.Tactic.NormNum

/-!
# Tests for the upper bound 0.4395 for the Berry–Esseen constant

The bound is applied to the fair coin with 100 tosses, to a skewed two-point law with 400
summands, and to an arbitrary standardized i.i.d. sequence.
-/

open MeasureTheory ProbabilityTheory BerryEsseenModel BerryEsseenConstant BerryEsseenWanted
open scoped NNReal

namespace MathlibExtTest.Probability.BerryEsseenConstantXiaoLi2026UnverifiedUpperBoundHolds

/-- The proposition is the numerical bound for the infimum `value`, and it improves on `1 / 2`. -/
example : value < 1 / 2 :=
  lt_of_le_of_lt (show value ≤ 4395 / 10000 from xiaoLi2026UnverifiedUpperBound_holds)
    (by norm_num)

/-- The coefficient `0.4395` bounds the Kolmogorov error of every standardized law. -/
theorem error_le {μ : Measure ℝ} (hμ : IsStandardizedLaw μ) (n : ℕ+) :
    kolmogorovError μ n ≤ 4395 / 10000 * thirdMoment μ / Real.sqrt (n.1 : ℝ) :=
  (isAdmissible_iff_value_le _).2 xiaoLi2026UnverifiedUpperBound_holds μ hμ n

/-- The bound for a sample size that is the square of a nonnegative number `s`. -/
theorem error_le_of_sq {μ : Measure ℝ} (hμ : IsStandardizedLaw μ) (n : ℕ+) {s : ℝ} (hs : 0 ≤ s)
    (hn : (n.1 : ℝ) = s ^ 2) : kolmogorovError μ n ≤ 4395 / 10000 * thirdMoment μ / s := by
  have h := error_le hμ n
  rwa [hn, Real.sqrt_sq hs] at h

/-- For 100 tosses of a fair coin the Kolmogorov error is at most `0.04395`. -/
example : kolmogorovError symmetricBernoulliLaw ⟨100, by norm_num⟩ ≤ 4395 / 100000 := by
  have h := error_le_of_sq symmetricBernoulli_isStandardized ⟨100, by norm_num⟩ (s := 10)
    (by norm_num) (by norm_num)
  rw [symmetricBernoulli_thirdMoment] at h
  exact h.trans (by norm_num)

/-- The skewed standardized law with mass `1 / 5` at `2` and mass `4 / 5` at `-1 / 2`. -/
noncomputable def skewed : Measure ℝ :=
  ((1 / 5 : ℝ≥0) : ENNReal) • Measure.dirac 2 + ((4 / 5 : ℝ≥0) : ENNReal) • Measure.dirac (-1 / 2)

instance : IsProbabilityMeasure skewed where
  measure_univ := by
    simp only [skewed, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    norm_cast
    norm_num

theorem skewed_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂skewed = 1 / 5 * f 2 + 4 / 5 * f (-1 / 2) := by
  have h₁ : Integrable f (Measure.dirac 2) := integrable_dirac (by simp)
  have h₂ : Integrable f (Measure.dirac (-1 / 2)) := integrable_dirac (by simp)
  rw [skewed, integral_add_measure (h₁.smul_measure ENNReal.coe_ne_top)
    (h₂.smul_measure ENNReal.coe_ne_top)]
  simp [integral_smul_measure, integral_dirac]

theorem skewed_isStandardized : IsStandardizedLaw skewed := by
  have hmem (p : ENNReal) : MemLp id p skewed := by
    have hbound : ∀ᵐ x ∂skewed, ‖x‖ ≤ 2 := by
      rw [skewed, ae_add_measure_iff]
      refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩ <;>
        rw [ae_dirac_eq, Filter.eventually_pure, Real.norm_eq_abs, abs_le] <;> norm_num
    exact MemLp.of_bound measurable_id.aestronglyMeasurable 2 hbound
  refine ⟨inferInstance, ?_, ?_, hmem 3⟩
  · rw [skewed_integral]; norm_num
  · rw [variance_eq_sub (hmem 2)]
    change (∫ x, x ^ 2 ∂skewed) - (∫ x, x ∂skewed) ^ 2 = 1
    rw [skewed_integral, skewed_integral]; norm_num

theorem skewed_thirdMoment : thirdMoment skewed = 17 / 10 := by
  rw [thirdMoment, skewed_integral, abs_of_pos (by norm_num), abs_of_neg (by norm_num)]
  norm_num

/-- For 400 summands with the skewed law the Kolmogorov error is at most `0.0373575`. -/
example : kolmogorovError skewed ⟨400, by norm_num⟩ ≤ 373575 / 10000000 := by
  have h := error_le_of_sq skewed_isStandardized ⟨400, by norm_num⟩ (s := 20)
    (by norm_num) (by norm_num)
  rw [skewed_thirdMoment] at h
  exact h.trans (by norm_num)

/-- The bound for an arbitrary standardized i.i.d. sequence. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} (h : IsIIDModel P X)
    (n : ℕ+) (x : ℝ) :
    |cdf (P.map fun ω ↦ (∑ i ∈ Finset.range n.1, X i ω) / Real.sqrt (n.1 : ℝ)) x - normalCDF x| ≤
      4395 / 10000 * (∫ ω, |X 0 ω| ^ 3 ∂P) / Real.sqrt (n.1 : ℝ) :=
  iid_bound ((isAdmissible_iff_value_le _).2 xiaoLi2026UnverifiedUpperBound_holds) h n x

end MathlibExtTest.Probability.BerryEsseenConstantXiaoLi2026UnverifiedUpperBoundHolds
