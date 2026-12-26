/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.VerticalError
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Shifting the vertical integral of a regular factor

Suppose `1 ≤ l`, `0 < d ≤ 1`, `1 ≤ 2 l d`, `H ≥ 0`, and `R ≥ exp(2l)`. Shift the
integration line from two to `-d`. The regular factor is holomorphic near the closed
rectangle of heights `-R` to `R` and bounded in norm there by `8 l H`. The stronger
bound `H` on the part of the left edge with `|im w| ≤ 1/2` gives a vertical contribution
at most `168 l H exp(-l d)`.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex Set RectilinearRectangle

variable {l R H d : ℝ} {f : ℂ → ℂ}

private lemma shifted_integral (hl : 1 ≤ l) (hd : 0 < d) (hd' : 1 ≤ 2 * l * d) (hH : 0 ≤ H)
    (hR : 0 ≤ R)
    (hfar : ∀ y ∈ Icc (-R) R, ‖f (-d + y * I)‖ ≤ 8 * l * H)
    (hnear : ∀ y : ℝ, |y| ≤ 1 / 2 → ‖f (-d + y * I)‖ ≤ H) :
    ‖vertical R (-d) (fun w => f w * exp (l * w))‖ ≤ 168 * l * H * Real.exp (-l * d) := by
  let E := Real.exp (-l * d)
  have he : 0 < E := Real.exp_pos _
  have hl' : 0 < l := by linarith
  refine (norm_vertical_le (d := d) (A := 2 * l * H * E) (B := 40 * l * H * E)
    hR hd (by positivity) (by positivity) ?_).trans ?_
  · intro y hy
    have hw : ‖(((-d : ℝ) : ℂ) + y * I)‖ ^ 2 = y ^ 2 + d ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp
      ring
    have hex : ‖exp ((l : ℂ) * (((-d : ℝ) : ℂ) + y * I))‖ = E := by simp [norm_exp, E]
    rw [norm_mul, hex, hw, ofReal_neg]
    by_cases h : |y| ≤ 1 / 2
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ H * E := mul_le_mul_of_nonneg_right (hnear y h) he.le
        _ ≤ H * E * (2 * l * d) := le_mul_of_one_le_right (by positivity) hd'
        _ = _ := by ring
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : y ^ 2 + 1 ^ 2 ≤ 5 * (y ^ 2 + d ^ 2) := by
        nlinarith [sq_abs y, show 1 / 2 ≤ |y| by linarith]
      calc
        _ ≤ (8 * l * H) * E * (5 * (y ^ 2 + d ^ 2)) := by gcongr; exact hfar y hy
        _ = _ := by ring
  · change _ ≤ 168 * l * H * E
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le
      (show 0 ≤ 2 * l * H * E + 40 * l * H * E by positivity)]

/-- Suppose `1 ≤ l`, `0 < d ≤ 1`, `1 ≤ 2 l d`, `H ≥ 0`, and `exp(2l) ≤ R`. Let `f` be
holomorphic on an open neighborhood of the rectangle with real parts from `-d` to two and
imaginary parts from `-R` to `R`. If `‖f‖ ≤ 8 l H` there and `‖f(-d + i y)‖ ≤ H` for
`|y| ≤ 1/2`, then the error of the numerator `f(w) exp(l w)` is at most
`48 H + 168 l H exp(-l d)`. -/
theorem regular_error {U : Set ℂ} (hl : 1 ≤ l) (hd : 0 < d) (hd1 : d ≤ 1) (hd' : 1 ≤ 2 * l * d)
    (hH : 0 ≤ H) (hR : Real.exp (2 * l) ≤ R)
    (hU : IsOpen U) (hsub : (ofBounds (-d) 2 (-R) R).carrier ⊆ U)
    (hf : DifferentiableOn ℂ f U)
    (hfar : ∀ x ∈ Icc (-d) (2 : ℝ), ∀ y ∈ Icc (-R) R, ‖f (x + y * I)‖ ≤ 8 * l * H)
    (hnear : ∀ y : ℝ, |y| ≤ 1 / 2 → ‖f (-d + y * I)‖ ≤ H) :
    ‖verticalError R (fun w => f w * exp (l * w))‖ ≤
      48 * H + 168 * l * H * Real.exp (-l * d) := by
  have hr := (Real.exp_pos _).trans_le hR
  have hl' : 0 < l := by linarith
  have hlR : l ≤ R := by linarith [Real.add_one_le_exp (2 * l)]
  have hhor (x) (hx : x ∈ Icc (-d) (2 : ℝ)) (y : ℝ) (hy : |y| = R) :
      ‖f (x + y * I) * exp ((l : ℂ) * (x + y * I))‖ ≤ 8 * l * H * R := by
    rw [norm_mul, norm_exp]
    refine mul_le_mul (hfar x hx y (abs_le.mp hy.le)) ?_ (by positivity) (by positivity)
    refine (Real.exp_le_exp.mpr ?_).trans hR
    simp
    nlinarith [hx.2]
  refine (vertical_deriv_bound (neg_lt_zero.mpr hd) (by norm_num) hr hU hsub
    (hf.mul (by fun_prop)) hhor).trans (add_le_add ?_
      (shifted_integral hl hd hd' hH hr.le (by
        simpa using hfar (-d) ⟨le_rfl, by linarith⟩) hnear))
  rw [abs_of_pos (by linarith : (0 : ℝ) < 2 - -d), div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2 * (8 * R * H * R) * 3 := by gcongr <;> linarith
    _ = _ := by ring

end MathlibExt.NumberTheory.ShiftedZetaMoments
