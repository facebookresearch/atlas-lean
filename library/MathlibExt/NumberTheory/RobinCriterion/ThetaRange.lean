/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.ChebyshevThetaBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Linear bounds on Chebyshev's theta function from one thousand

The elementary log bound at `√x / 31` controls both logarithmic errors in the
explicit estimates throughout the half-line.
-/

namespace MetaMathlibExt.Robin

private theorem coefficient :
    let a := Real.log (((2 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) *
      (5 : ℝ) ^ (1 / 5 : ℝ)) / (30 : ℝ) ^ (1 / 30 : ℝ))
    0.921 < a ∧ a < 0.922 := by
  dsimp only
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
    Real.log_rpow (by norm_num), Real.log_rpow (by norm_num), Real.log_rpow (by norm_num),
    show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9,
    Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private theorem log_control {x : ℝ} (hx : 1000 ≤ x) :
    Real.sqrt x ≤ x / 31 ∧ Real.log x ≤ 0.0073 * x ∧ Real.log x ^ 2 ≤ 0.051 * x := by
  have hx0 : 0 < x := by linarith
  have hs : 31 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  have he := Real.sq_sqrt hx0.le
  have hb : Real.sqrt x ≤ x / 31 := by nlinarith
  have hu := Real.log_le_log (by norm_num : (0 : ℝ) < 31)
    (show (31 : ℝ) ≤ 2 ^ 5 by norm_num)
  rw [Real.log_pow] at hu
  have hl := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / 31 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hx0.le] at hl
  have h : Real.log x ≤ 7 / 31 * Real.sqrt x := by
    push_cast at hu
    linarith [Real.log_two_lt_d9]
  have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ x)) h 2
  rw [mul_pow, he] at hsq
  exact ⟨hb, by linarith, by linarith⟩

/-- For all real `x ≥ 1000` Chebyshev's theta function is strictly between
`0.8x` and `1.2x`, by estimating the errors in `chebyshev_theta_explicit_bounds`. -/
public theorem theta_range {x : ℝ} (hx : 1000 ≤ x) :
    0.8 * x < Chebyshev.theta x ∧ Chebyshev.theta x < 1.2 * x := by
  have h := chebyshev_theta_explicit_bounds x (by linarith)
  have hx0 : 0 ≤ x := by linarith
  have hl : 1.79 < Real.log 6 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  have h4 : 5 / (4 * Real.log 6) ≤ 0.7 := by
    rw [div_le_iff₀ (by linarith : 0 < 4 * Real.log 6)]
    linarith
  have h8 : 5 / (8 * Real.log 6) ≤ 0.35 := by
    rw [div_le_iff₀ (by linarith : 0 < 8 * Real.log 6)]
    linarith
  obtain ⟨hs, hlog, hsq⟩ := log_control hx
  obtain ⟨ha, hb⟩ := coefficient
  have hax := mul_le_mul_of_nonneg_right ha.le hx0
  have hbx := mul_le_mul_of_nonneg_right hb.le hx0
  have has := mul_le_mul_of_nonneg_right ha.le (Real.sqrt_nonneg x)
  have hbs := mul_le_mul_of_nonneg_right hb.le (Real.sqrt_nonneg x)
  constructor
  · linarith only [h.2, hax, hbs, hs, hlog, hsq, hx,
      mul_le_mul_of_nonneg_right h8 (sq_nonneg (Real.log x))]
  · linarith only [h.1, hbx, has, Real.sqrt_nonneg x, hlog, hsq, hx,
      mul_le_mul_of_nonneg_right h4 (sq_nonneg (Real.log x))]

end MetaMathlibExt.Robin
