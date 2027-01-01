/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.LocalPoles
import MathlibExt.NumberTheory.ShiftedZetaMoments.LogSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Moving horizontally from the critical line

For `LocalZeros v H Z`, the weighted sum of inverse squared distances is nonincreasing
along `x + i v` for `x > 1/2`. At nonzeros of zeta with `1/2 ≤ x ≤ 2`, the signed
estimate bounds the real part of the negative logarithmic derivative. Under the Riemann
hypothesis, if `v > 0` and zeta is nonzero at `1/2 + i v`, this controls the change
in its log norm between that point and `x + i v` for `1/2 ≤ x ≤ 2`.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex Metric Set

variable {H v x y : ℝ} {Z : Finset ℂ}

/-- The sum of inverse squared distances with natural multiplicities is nonnegative for all
points, using division by zero equal to zero. -/
theorem inverseSquares_nonneg (Z : Finset ℂ) (s : ℂ) : 0 ≤ inverseSquares Z s :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- For a set satisfying `LocalZeros v H`, moving from `x + i v` to `y + i v` with
`1/2 < x ≤ y` does not increase the inverse squared distance sum. -/
theorem LocalZeros.inverseSquares_le (h : LocalZeros v H Z) (hx : 1 / 2 < x) (hy : x ≤ y) :
    inverseSquares Z (y + v * I) ≤ inverseSquares Z (x + v * I) := by
  refine Finset.sum_le_sum fun a ha => ?_
  have hr := h.critical a ha
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [add_re, sub_re, ofReal_re, add_im, sub_im, ofReal_im, mul_re, mul_im, I_re, I_im,
    hr, mul_zero, mul_one, add_zero, sub_zero, zero_add]
  refine div_le_div₀ (by positivity) le_rfl ?_ ?_
  · nlinarith [sq_nonneg (v - a.im)]
  · nlinarith

/-- For a set satisfying `LocalZeros v H` and `1/2 ≤ x ≤ 2`, at nonzero values of zeta the
real part of the negative logarithmic derivative plus `(x - 1/2)` times the local inverse
squared distance sum is at most `H`. -/
theorem LocalZeros.horizontal (h : LocalZeros v H Z) (hx : 1 / 2 ≤ x) (hx' : x ≤ 2)
    (hn : riemannZeta (x + v * I) ≠ 0) :
    (-logDeriv riemannZeta (x + v * I)).re +
      (x - 1 / 2) * inverseSquares Z (x + v * I) ≤ H := by
  have hmem : ((x : ℂ) + v * I) ∈ closedBall (2 + v * I : ℂ) (7 / 4) := by
    rw [mem_closedBall, dist_eq_norm, add_sub_add_right_eq_sub,
      show (x : ℂ) - 2 = ((x - 2 : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [neg_re, inverseSquares, Finset.mul_sum, ← le_sub_iff_add_le]
  refine (h.signed hmem hn).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [show ((x : ℂ) + v * I).re = x by simp]
  ring

/-- For `LocalZeros v H Z` at positive height under the Riemann hypothesis, if zeta is nonzero
at `1/2 + i v`, then its log norm there exceeds its log norm at `x + i v`, `1/2 ≤ x ≤ 2`,
by at most `H * (x - 1/2)`. -/
theorem LocalZeros.from_critical (h : LocalZeros v H Z) (rh : RiemannHypothesis) (hv : 0 < v)
    (hn : riemannZeta (1 / 2 + v * I) ≠ 0) (hx : 1 / 2 ≤ x) (hx' : x ≤ 2) :
    Real.log ‖riemannZeta (1 / 2 + v * I)‖ ≤
      Real.log ‖riemannZeta (x + v * I)‖ + H * (x - 1 / 2) := by
  let F := fun t : ℝ => Real.log ‖riemannZeta (t + v * I)‖ + H * t
  have hd (t) (ht : t ∈ Icc (1 / 2 : ℝ) 2) :
      ∃ u, HasDerivAt F u t ∧ 0 ≤ u := by
    have h1 : (t : ℂ) + v * I ≠ 1 := by
      intro he
      have := congrArg im he
      simp at this
      linarith
    have ht' : riemannZeta (t + v * I) ≠ 0 := by
      rcases ht.1.eq_or_lt with he | he
      · simpa [← he] using hn
      · exact zeta_ne_zero rh (by simpa using he) h1
    have hg := horizontal_log_norm (x := t) (z := v * I) (differentiableAt_riemannZeta h1) ht'
    refine ⟨_, hg.add ((hasDerivAt_id' t).const_mul H), ?_⟩
    have he := h.horizontal ht.1 ht.2 ht'
    rw [neg_re] at he
    linarith [mul_nonneg (sub_nonneg.mpr ht.1) (inverseSquares_nonneg Z (t + v * I))]
  have hdiff : DifferentiableOn ℝ F (Icc (1 / 2) 2) := fun t ht =>
    (hd t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdiff.continuousOn
    (hdiff.mono interior_subset) (fun t ht => by
      obtain ⟨u, hu, hu'⟩ := hd t (interior_subset ht)
      rwa [hu.deriv])
  have hle := hmono (left_mem_Icc.mpr (by norm_num)) ⟨hx, hx'⟩ hx
  simp only [F, ofReal_div, ofReal_one, ofReal_ofNat] at hle
  linarith

end MathlibExt.NumberTheory.ShiftedZetaMoments
