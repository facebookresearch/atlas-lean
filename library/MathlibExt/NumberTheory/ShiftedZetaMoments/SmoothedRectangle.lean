/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.SmoothedSeries
public import MathlibExt.NumberTheory.ShiftedZetaMoments.LocalPoles
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The smoothed explicit inequality for the negative logarithmic derivative

Suppose the Riemann hypothesis holds. Under the local bounds and height conditions of
`LocalZeros.smoothed_bound`, taking the real part of the squared kernel formula gives an
upper bound for `l h(s) + h'(s)` in real part, where `h = -ζ'/ζ`. It keeps the coefficient
one on the smoothed von Mangoldt sum and the damped inverse squared distances. The derivative
is retained for integration with respect to the real part.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex ArithmeticFunction

variable {H l R : ℝ} {Z : Finset ℂ} {s : ℂ}

private lemma vertical_mangoldt (hR : 4 ≤ R) (hE : Real.exp (2 * l) ≤ R) (hs : 0 ≤ s.re)
    (hM : (∑' n, ‖LSeries.term (fun k => (vonMangoldt k : ℂ)) 2 n‖) ≤ H) :
    ‖vertical R 2 (fun w => -logDeriv riemannZeta (s + w) * exp (l * w)) -
      2 * Real.pi * smoothedSum (fun n => (vonMangoldt n : ℂ)) s l‖ ≤ 6 * H := by
  let a : ℕ → ℂ := fun k => vonMangoldt k
  have hh : (2 : ℂ).re ≤ (s + 2).re := by simpa
  have hsum : LSeriesSummable a 2 := LSeriesSummable_vonMangoldt (by norm_num)
  have he : vertical R 2 (fun w => -logDeriv riemannZeta (s + w) * exp (l * w)) =
      vertical R 2 (fun w => LSeries a (s + w) * exp (l * w)) := by
    apply intervalIntegral.integral_congr
    intro t _
    have h : 1 < (s + (((2 : ℝ) : ℂ) + t * I)).re := by norm_num; linarith
    have h' : LSeries a (s + (((2 : ℝ) : ℂ) + t * I)) =
        -logDeriv riemannZeta (s + (((2 : ℝ) : ℂ) + t * I)) := by
      rw [logDeriv_apply, ← neg_div]
      exact LSeries_vonMangoldt_eq_deriv_riemannZeta_div h
    simp only [h']
  rw [he]
  have hsum' := hsum.of_re_le_re hh
  refine (vertical_LSeries_bound hsum' l (by linarith : 2 ≤ R)).trans ?_
  have ht := (summable_norm_iff.mpr hsum').tsum_le_tsum
    (LSeries.norm_term_le_of_re_le_re a hh) (summable_norm_iff.mpr hsum)
  exact mul_le_mul ((div_le_iff₀ (by linarith : 0 < R)).mpr (by linarith)) (ht.trans hM)
    (tsum_nonneg fun _ => norm_nonneg _) (by norm_num)

private lemma real_parts {A B D : ℝ} {I₀ X Y : ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : ‖I₀ - 2 * Real.pi * X‖ ≤ A + 2 * Real.pi * D)
    (hY : ‖I₀ - 2 * Real.pi * Y‖ ≤ B) :
    X.re ≤ Y.re + A + B + D := by
  have h1 := (abs_le.mp ((abs_re_le_norm _).trans hX)).1
  have h2 := (re_le_norm _).trans hY
  simp only [sub_re, mul_re, mul_im, ofReal_im, ofReal_re, re_ofNat, im_ofNat,
    mul_zero, zero_mul, add_zero, sub_zero] at h1 h2
  nlinarith [Real.pi_gt_three]

/-- Assume the Riemann hypothesis, `1 ≤ l`, `4 ≤ R`, `exp(2l) ≤ R`,
`1/2 + 1/l ≤ re s ≤ 2`, and `im s > R`. Suppose `H ≥ 0` bounds the local estimates within
`R` of `im s`, the norm of the logarithmic derivative for real parts at least two, and the
absolute von Mangoldt series at two. Take `Z` satisfying `LocalZeros s.im H Z`.
Then `Re(l h(s) + h'(s))`, for `h = -ζ'/ζ`, is at most
the real part of the smoothed von Mangoldt sum plus `86 H + 168 l H exp(-l (re s - 1/2) / 2)`
and `exp(-l (re s - 1/2))` times the local inverse squared distance sum. -/
theorem LocalZeros.smoothed_bound (h : LocalZeros s.im H Z) (rh : RiemannHypothesis)
    (hl : 1 ≤ l) (hR : 4 ≤ R) (hE : Real.exp (2 * l) ≤ R) (hH : 0 ≤ H)
    (hs : 1 / 2 + 1 / l ≤ s.re) (hs' : s.re ≤ 2) (hi : R < s.im)
    (hz : ∀ u : ℝ, |u - s.im| ≤ R → ∃ Y, LocalZeros u H Y)
    (hab : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ H)
    (hM : (∑' n, ‖LSeries.term (fun k => (vonMangoldt k : ℂ)) 2 n‖) ≤ H) :
    l * (-logDeriv riemannZeta s).re + (deriv (-logDeriv riemannZeta) s).re ≤
      (smoothedSum (fun n => (vonMangoldt n : ℂ)) s l).re +
      86 * H + 168 * l * H * Real.exp (-l * ((s.re - 1 / 2) / 2)) +
      Real.exp (-l * (s.re - 1 / 2)) * inverseSquares Z s := by
  have hl' : 0 < l := by linarith
  have hs0 : 1 / 2 < s.re := by linarith [one_div_pos.mpr hl']
  have hn : s ≠ 1 := by rintro rfl; norm_num at hi; linarith
  have hd := neg_logDeriv_differentiableAt hn (zeta_ne_zero rh hs0 hn)
  have he : deriv (fun w => -logDeriv riemannZeta (s + w) * exp (l * w)) 0 =
      deriv (-logDeriv riemannZeta) s + (-logDeriv riemannZeta s) * l := by
    have h1 : HasDerivAt (-logDeriv riemannZeta) (deriv (-logDeriv riemannZeta) s) (s + 0) :=
      by simpa using hd.hasDerivAt
    have h2 := (h1.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_add s)).fun_mul
      (((hasDerivAt_id' (0 : ℂ)).const_mul (l : ℂ)).cexp)
    simpa using! h2.deriv
  have hb := h.vertical_bound rh hl hR hE hH hs hs' hi hz hab
  rw [verticalError, he, mul_assoc (2 * Real.pi)] at hb
  have hr := real_parts (by positivity) (by positivity) hb
    (vertical_mangoldt hR hE (by linarith : 0 ≤ s.re) hM)
  rw [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hr
  linarith

end MathlibExt.NumberTheory.ShiftedZetaMoments
