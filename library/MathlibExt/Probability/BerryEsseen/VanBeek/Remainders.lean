/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Remainder estimates for the characteristic function

On the negative real half-plane the complex exponential has modulus
at most one. Bounding successive remainders on radial segments gives
the quadratic and cubic estimates with factorial denominators.
For the upper bound on the cosine we need a smaller cubic coefficient.
We use a quartic polynomial near zero and a parabola centered at π
on the rest of the positive half-line.
-/

public section

namespace BerryEsseen.VanBeek

open Real

private theorem exp_linear {z : ℂ} (hz : z.re ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (t * z) - 1‖ ≤ t * ‖z‖ := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun r : ℝ => Complex.exp (r * z) - 1)
    (B := fun r => r * ‖z‖) (b := t) (a := 0) (by fun_prop)
    (fun r _ => ((((hasDerivAt_id' r).ofReal_comp.mul_const z).cexp).sub_const 1).hasDerivWithinAt)
    (by simp) (fun r => (hasDerivAt_id' r).mul_const _) ?_ ⟨ht, le_rfl⟩
  intro x hx
  simp only [Complex.ofReal_one, one_mul, norm_mul, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hx.1 hz))

private theorem exp_quadratic {z : ℂ} (hz : z.re ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (t * z) - 1 - t * z‖ ≤ t ^ 2 / 2 * ‖z‖ ^ 2 := by
  have hd (x : ℝ) := (hasDerivAt_id' x).ofReal_comp.mul_const z
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun r : ℝ => Complex.exp (r * z) - 1 - r * z)
    (B := fun r => r ^ 2 / 2 * ‖z‖ ^ 2) (b := t) (a := 0) (by fun_prop)
    (fun r _ => (((hd r).cexp.sub_const 1).sub (hd r)).hasDerivWithinAt)
    (by simp) (fun r => (((hasDerivAt_id' r).pow 2).div_const 2).mul_const _) ?_ ⟨ht, le_rfl⟩
  intro x hx
  simp only [Complex.ofReal_one, one_mul]
  rw [show Complex.exp (x * z) * z - z = (Complex.exp (x * z) - 1) * z by ring,
    norm_mul]
  refine (mul_le_mul_of_nonneg_right (exp_linear hz hx.1) (norm_nonneg z)).trans_eq ?_
  norm_num
  ring

/-- For `z` with nonpositive real part, the error of the quadratic
Taylor polynomial for the exponential has norm at most `‖z‖³/6`.
This follows from `image_norm_le_of_norm_deriv_right_le_deriv_boundary`
applied successively along the segment from zero to `z`. -/
theorem exp_cubic {z : ℂ} (hz : z.re ≤ 0) :
    ‖Complex.exp z - 1 - z - z ^ 2 / 2‖ ≤ ‖z‖ ^ 3 / 6 := by
  have hd (x : ℝ) := (hasDerivAt_id' x).ofReal_comp.mul_const z
  have h : ‖Complex.exp ((1 : ℝ) * z) - 1 - (1 : ℝ) * z - ((1 : ℝ) * z) ^ 2 / 2‖ ≤
      (1 : ℝ) ^ 3 / 6 * ‖z‖ ^ 3 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun r : ℝ => Complex.exp (r * z) - 1 - r * z - (r * z) ^ 2 / 2)
      (B := fun r => r ^ 3 / 6 * ‖z‖ ^ 3) (b := 1) (a := 0) (by fun_prop)
      (fun r _ => ((((hd r).cexp.sub_const 1).sub (hd r)).sub
        (((hd r).pow 2).div_const 2)).hasDerivWithinAt)
      (by simp) (fun r => (((hasDerivAt_id' r).pow 3).div_const 6).mul_const _) ?_
      ⟨zero_le_one, le_rfl⟩
    intro x hx
    norm_num
    rw [show Complex.exp (x * z) * z - z - 2 * (x * z) * z / 2 =
      (Complex.exp (x * z) - 1 - x * z) * z by ring, norm_mul]
    refine (mul_le_mul_of_nonneg_right (exp_quadratic hz hx.1) (norm_nonneg z)).trans_eq ?_
    ring
  simpa [div_eq_mul_inv, mul_comm] using h

/-- For a real argument `u`, replacing the standard Gaussian
characteristic function by `1 - u²/2` incurs an error at most `u⁴/8`. -/
theorem gaussian_quartic (u : ℝ) :
    ‖Complex.exp (-(u : ℂ) ^ 2 / 2) - 1 + (u : ℂ) ^ 2 / 2‖ ≤ u ^ 4 / 8 := by
  have hn : (↑(-(u ^ 2) / 2 : ℝ) : ℂ).re ≤ 0 := by
    rw [Complex.ofReal_re]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have h := exp_quadratic hn zero_le_one
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith : -(u ^ 2) / 2 ≤ 0)] at h
  push_cast at h
  simp only [one_mul, neg_div, sub_neg_eq_add, neg_neg] at h
  rw [neg_div]
  refine h.trans_eq ?_
  ring

private theorem cos_quartic {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f (y : ℝ) := 1 - y * y / 2 + (y * y) * (y * y) / 24 - cos y
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by unfold f; fun_prop) (by unfold f; fun_prop)
    rw [interior_Ici]
    intro y hy
    simp (disch := fun_prop) [f]
    linarith [sin_ge_sub_cube (Set.mem_Ioi.mp hy).le]
  have h := hm (Set.mem_Ici.mpr le_rfl) hx hx
  simp [f] at h
  linarith

/-- At all real `x`, the cosine is at most `1 - x²/2 + |x|³/10`.
The estimate near zero uses `Real.sin_ge_sub_cube`, and the large
argument estimate uses `Real.one_sub_sq_div_two_le_cos` at `x - π`. -/
theorem cos_cubic (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + |x| ^ 3 / 10 := by
  rw [← cos_abs, ← sq_abs]
  generalize hy : |x| = y
  have h₀ : 0 ≤ y := hy ▸ abs_nonneg _
  rcases le_total y (12 / 5) with h | h
  · refine (cos_quartic h₀).trans ?_
    linarith [mul_le_mul_of_nonneg_right h (pow_nonneg h₀ 3)]
  have hc := one_sub_sq_div_two_le_cos (x := y - π)
  rw [cos_sub_pi] at hc
  have hp : π ^ 2 ≤ (3142 / 1000 : ℝ) ^ 2 := by nlinarith [pi_lt_d4, pi_pos]
  linarith [mul_le_mul_of_nonneg_right pi_gt_d4.le h₀,
    mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (y - 41 / 10)), sq_nonneg (y - 127 / 30)]

end BerryEsseen.VanBeek
