/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.Grid
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The large-ratio case

For a standardized law, integrate the square of `1 - xy` to bound
the probability of `y ≤ -x` when `x ≥ 0`. The maximum Gaussian density
bounds the opposing change in the standard normal cdf near zero.
Reflection gives an absolute discrepancy at most `0.55` without any
continuity assumption on the standardized law.
-/

public section

namespace BerryEsseen.VanBeek

open MeasureTheory ProbabilityTheory BerryEsseenModel Set

variable {μ : Measure ℝ}

/-- For a standardized law and `x ≥ 0`, the probability of the closed
left tail ending at `-x` is at most `1/(1+x²)`. -/
theorem left_tail (h : IsStandardizedLaw μ) {x : ℝ} (hx : 0 ≤ x) :
    cdf μ (-x) ≤ 1 / (1 + x ^ 2) := by
  let := h.probability
  have h₂ : MemLp id 2 μ := h.third_moment.mono_exponent (by norm_num)
  have hi : Integrable (fun y => y) μ := h₂.integrable (by norm_num)
  have hs : Integrable (fun y => y ^ 2) μ := h₂.integrable_sq
  have ha := (integrable_const (μ := μ) (1 : ℝ)).sub' (hi.const_mul (2 * x))
  have hb := hs.const_mul (x ^ 2)
  have hm := integral_mono ((integrable_const (μ := μ) ((1 + x ^ 2) ^ 2)).indicator
      (measurableSet_Iic (a := -x))) (ha.fun_add hb) (by
    intro y
    by_cases hy : y ∈ Iic (-x)
    · rw [indicator_of_mem hy]
      have hy' := mul_le_mul_of_nonneg_left (mem_Iic.mp hy) hx
      have hs' : 1 + x ^ 2 ≤ 1 - x * y := by nlinarith
      linarith [pow_le_pow_left₀ (by positivity) hs' 2]
    rw [indicator_of_notMem hy]
    nlinarith [sq_nonneg (1 - x * y)])
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
    integral_add ha hb, integral_sub (integrable_const _) (hi.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, h.mean_zero,
    integral_const_mul, second_moment h] at hm
  have hp : 0 < 1 + x ^ 2 := by positivity
  rw [cdf_eq_real, le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ hp
  linarith

private theorem gaussian_lower {x : ℝ} (hx : 0 ≤ x) :
    1 / 2 - 2 / 5 * x ≤ cdf (gaussianReal 0 1) (-x) := by
  let f (y : ℝ) := 2 / 5 * y - cdf (gaussianReal 0 1) y
  have hd (y : ℝ) : HasDerivAt f (2 / 5 - gaussianPDFReal 0 1 y) y := by
    simpa only [mul_one] using!
      (((hasDerivAt_id' y).const_mul (2 / 5 : ℝ)).sub (hasDerivAt_stdNormal_cdf y))
  have hm : Monotone f := monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    fun y => (hd y).deriv.symm ▸ sub_nonneg.mpr ((std_density_le y).trans density_max_bound)
  have he := hm hx
  simp only [f, cdf_gaussianReal_zero, mul_zero] at he
  rw [cdf_gaussianReal_neg]
  linarith

private theorem rational_bound {x : ℝ} (hu : x ≤ 1) :
    1 / 2 + 2 / 5 * x - x ^ 2 / (1 + x ^ 2) ≤ 55 / 100 := by
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  rcases le_total x (1 / 2) with h | h
  · nlinarith [sq_nonneg (17 * x - 4), mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)]
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hu), sq_nonneg (x - 1 / 2)]

private theorem one_side (h : IsStandardizedLaw μ) (x : ℝ) :
    cdf μ x - cdf (gaussianReal 0 1) x ≤ 55 / 100 := by
  rcases le_total 0 x with hx | hx
  · have he := (monotone_cdf (gaussianReal 0 1)) hx
    rw [cdf_gaussianReal_zero] at he
    linarith [cdf_le_one μ x]
  have hn := neg_nonneg.mpr hx
  have hl := left_tail h hn
  rw [neg_neg] at hl
  rcases le_total (-x) 1 with hu | hu
  · have he := gaussian_lower hn
    rw [neg_neg] at he
    have ht : 1 / (1 + (-x) ^ 2) + (-x) ^ 2 / (1 + (-x) ^ 2) = 1 := by
      rw [← add_div, div_self (by positivity)]
    linarith [rational_bound hu]
  have ht : 1 / (1 + (-x) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith [cdf_nonneg (gaussianReal 0 1) x]

private theorem standardized_neg (h : IsStandardizedLaw μ) :
    IsStandardizedLaw (μ.map fun y => -y) := by
  let := h.probability
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [integral_map (f := fun y => y) measurable_neg.aemeasurable
      measurable_id.aestronglyMeasurable, integral_neg, h.mean_zero, neg_zero]
  · rw [variance_map measurable_id.aemeasurable measurable_neg.aemeasurable]
    exact (variance_neg (X := id)).trans h.variance_one
  rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable measurable_neg.aemeasurable]
  exact h.third_moment.neg

/-- For any standardized law, at every point its cdf differs from the
standard normal cdf by at most `55/100` in absolute value. -/
theorem cdf_error_le (h : IsStandardizedLaw μ) (x : ℝ) :
    |cdf μ x - cdf (gaussianReal 0 1) x| ≤ 55 / 100 := by
  let := h.probability
  exact abs_sub_le_iff.mpr ⟨one_side h x,
    (reflect_cdf_le μ x).trans (one_side (standardized_neg h) (-x))⟩

/-- For standardized input and a positive sample size such that
the third absolute moment divided by the square root of the sample
size is at least `7/10`, the Kolmogorov error is at most `0.7975`
times this ratio. This uses `BerryEsseenModel.error_le_iff`. -/
theorem error_large (h : IsStandardizedLaw μ) {n : ℕ+}
    (hδ : 7 / 10 ≤ thirdMoment μ / Real.sqrt (n.val : ℝ)) :
    kolmogorovError μ n ≤ 7975 / 10000 * (thirdMoment μ / Real.sqrt (n.val : ℝ)) := by
  rw [error_le_iff]
  exact fun x => (cdf_error_le (standardized_sum h n) x).trans (by linarith)

end BerryEsseen.VanBeek
