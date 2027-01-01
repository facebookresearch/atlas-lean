/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.CosineProduct
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Small frequencies and decay away from multiples

For reciprocal mass just below two, the total phase at small integer frequencies has
nonnegative cosine. Away from the nearest integer an individual absolute cosine has a
quadratic deficit, by the elementary cosine bound on the principal half-period.
-/

open Finset Real

namespace MathlibExt.NumberTheory.CrootUnitFractions

private theorem cos_pi_mul_nonneg {x : ℝ} (hx : |x| ≤ 1 / 2) : 0 ≤ cos (π * x) := by
  have h := mul_le_mul_of_nonneg_left hx pi_pos.le
  rw [← abs_of_pos pi_pos, ← abs_mul, abs_of_pos pi_pos] at h
  have h' : |π * x| ≤ π / 2 := by linarith
  exact cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp h').1 (abs_le.mp h').2

/-- When every denominator is at least `N > 0` and the reciprocal mass lies in `[2-3/N,2]`,
the real part of the generating product is nonnegative at every integer `h` with `6*|h| ≤ N`. -/
public theorem re_exponentialProduct_nonneg_small {D : Finset ℕ} {N : ℝ} {h : ℤ}
    (hN : 0 < N) (hmin : ∀ n ∈ D, N ≤ (n : ℝ))
    (hlo : 2 - 3 / N ≤ ∑ n ∈ D, (n : ℝ)⁻¹) (hup : (∑ n ∈ D, (n : ℝ)⁻¹) ≤ 2)
    (hh : 6 * |(h : ℝ)| ≤ N) : 0 ≤ (exponentialProduct D h).re := by
  let m := ∑ n ∈ D, (n : ℝ)⁻¹
  have hs (n : ℕ) (hn : n ∈ D) : 0 ≤ cos (π * (h : ℝ) / n) := by
    rw [mul_div_assoc]
    apply cos_pi_mul_nonneg
    have hn' : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
    rw [abs_div, hn', div_le_iff₀ (hN.trans_le (hmin n hn))]
    linarith [hmin n hn, abs_nonneg (h : ℝ)]
  have hdiff : |(h : ℝ) * (m - 2)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hup)]
    calc
      _ ≤ (N / 6) * (3 / N) := mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = _ := by field_simp; norm_num
  have hphase : 0 ≤ cos (π * (h : ℝ) * m) := by
    rw [show π * (h : ℝ) * m = π * (h * (m - 2)) + h * (2 * π) by ring, cos_add_int_mul_two_pi]
    exact cos_pi_mul_nonneg hdiff
  rw [re_exponentialProduct]
  exact mul_nonneg (mul_nonneg (by positivity) (prod_nonneg hs)) hphase

/-- The absolute cosine at `π*x` is at most `exp (-2 * |x-round x|²)` for each real `x`. -/
public theorem abs_cos_pi_mul_le_exp (x : ℝ) :
    |cos (π * x)| ≤ exp (-(2 * |x - round x| ^ 2)) := by
  let z := x - round x
  have hz : |z| ≤ 1 / 2 := abs_sub_round x
  have hpi : |π * z| ≤ π := by
    rw [abs_mul, abs_of_pos pi_pos]
    linarith [mul_le_mul_of_nonneg_left hz pi_pos.le, pi_pos]
  have hc := cos_le_one_sub_mul_cos_sq hpi
  have heq : |cos (π * x)| = cos (π * z) := by
    rw [show π * x = π * z + (round x : ℝ) * π by dsimp [z]; ring, cos_add_int_mul_pi,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_nonneg (cos_pi_mul_nonneg hz)]
  rw [heq, sq_abs]
  change cos (π * z) ≤ exp (-(2 * z ^ 2))
  refine hc.trans ?_
  rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ pi_pos.ne')]
  linarith [add_one_le_exp (-(2 * z ^ 2))]

end MathlibExt.NumberTheory.CrootUnitFractions
