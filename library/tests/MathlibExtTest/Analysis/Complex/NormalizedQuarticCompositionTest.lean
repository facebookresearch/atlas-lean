/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.KoebeQuarter
import MathlibExt.Analysis.Complex.NormalizedQuarticComposition

/-!
# Tests for normalized quartic compositions

These examples exercise the unit-disc injectivity and normalization API,
including a client of the Koebe quarter theorem and explicit collisions.
-/

open Complex

private theorem unitDisc_endpoint :
    Set.InjOn (normalizedQuarticComposition 1) (Metric.ball (0 : ℂ) 1) :=
  injOn_normalizedQuarticComposition le_rfl

-- A non-endpoint parameter, with two distinct inputs in the disc.
private theorem distinctImages_two :
    normalizedQuarticComposition 2 0 ≠ normalizedQuarticComposition 2 (1 / 2) := by
  intro heq
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hw : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  have h := injOn_normalizedQuarticComposition (c := 2) (by norm_num) hz hw heq
  norm_num at h

-- An exact non-endpoint value checks that the parameter changes the coefficients.
private theorem value_two_at_half : normalizedQuarticComposition 2 (1 / 2) = 105 / 128 := by
  norm_num [normalizedQuarticComposition]

-- The production declarations discharge all four hypotheses of the Koebe quarter theorem.
private theorem quarterDisc_subset_image {c : ℝ} (hc : 1 ≤ c) :
    Metric.ball (0 : ℂ) (1 / 4 : ℝ) ⊆ normalizedQuarticComposition c '' Metric.ball 0 1 :=
  MathlibExt.Analysis.Complex.KoebeQuarterWanted.koebe_quarter _
    (fun z _ ↦ (hasDerivAt_normalizedQuarticComposition c z).differentiableAt.differentiableWithinAt)
    (injOn_normalizedQuarticComposition hc)
    (normalizedQuarticComposition_zero c)
    (deriv_normalizedQuarticComposition_zero hc)

-- The disc of injectivity cannot be enlarged about the same center.
private theorem not_injOn_largerDisc (c : ℝ) {r : ℝ} (hr : 1 < r) :
    ¬ Set.InjOn (normalizedQuarticComposition c) (Metric.ball (0 : ℂ) r) := by
  intro hinj
  let t : ℝ := min ((r - 1) / 2) (1 / 2)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht₁ : t ≤ 1 / 2 := min_le_right _ _
  have htr : t ≤ (r - 1) / 2 := min_le_left _ _
  have hplus : ((-1 + t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    linarith
  have hminus : ((-1 - t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    linarith
  have heq : normalizedQuarticComposition c ((-1 + t : ℝ) : ℂ) =
      normalizedQuarticComposition c ((-1 - t : ℝ) : ℂ) := by
    unfold normalizedQuarticComposition
    push_cast
    ring
  have hre := congrArg Complex.re (hinj hplus hminus heq)
  simp only [ofReal_re] at hre
  linarith

private theorem deriv_neg_one (c : ℝ) : deriv (normalizedQuarticComposition c) (-1) = 0 := by
  rw [(hasDerivAt_normalizedQuarticComposition c (-1)).deriv]
  simp

-- At parameter one, the real part of the derivative is negative at `3i/4`, a point inside the disk.
private theorem re_deriv_neg_at_three_quarters_I :
    (3 / 4 : ℂ) * I ∈ Metric.ball (0 : ℂ) 1 ∧
      (deriv (normalizedQuarticComposition 1) ((3 / 4 : ℂ) * I)).re < 0 := by
  constructor
  · rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_div, norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_ofNat]
    norm_num
  · rw [(hasDerivAt_normalizedQuarticComposition 1 _).deriv]
    have hvalue : (2 * ((3 / 4 : ℂ) * I + 1) *
        (2 * ((3 / 4 : ℂ) * I + 1) ^ 2 + (↑(1 : ℝ) : ℂ)) / (4 + 2 * (↑(1 : ℝ) : ℂ))) =
        -1 / 8 + (47 / 32 : ℂ) * I := by
      rw [div_eq_iff (by norm_num)]
      apply Complex.ext <;> norm_num [pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re,
        Complex.div_im, Complex.normSq_apply]
    rw [hvalue]
    norm_num [Complex.mul_re, Complex.div_re, Complex.normSq_apply]

-- Dropping the restriction on the parameter altogether admits a collision inside the disc.
private theorem not_injOn_parameter_zero :
    ¬ Set.InjOn (normalizedQuarticComposition 0) (Metric.ball (0 : ℂ) 1) := by
  let z : ℂ := (-1 + I) / 2
  let w : ℂ := (-1 - I) / 2
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    have hnorm : ‖z‖ ^ 2 = 1 / 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num [z, Complex.div_re, Complex.div_im, Complex.normSq_apply]
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg z]
  have hw : w ∈ Metric.ball (0 : ℂ) 1 := by
    have hnorm : ‖w‖ ^ 2 = 1 / 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num [w, Complex.div_re, Complex.div_im, Complex.normSq_apply]
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg w]
  have heq : normalizedQuarticComposition 0 z = normalizedQuarticComposition 0 w := by
    simp only [normalizedQuarticComposition, Complex.ofReal_zero, zero_mul, add_zero]
    dsimp [z, w]
    linear_combination (I / 8) * Complex.I_sq
  intro hinj
  have heqIm := congrArg Complex.im (hinj hz hw heq)
  norm_num [z, w, Complex.div_im, Complex.normSq_apply] at heqIm

-- At `z = 1` and `c = 1` the value is `3`; at `c = -2` the totalized division gives zero.
private theorem normalizedQuartic_one_one : normalizedQuarticComposition 1 1 = 3 := by
  norm_num [normalizedQuarticComposition]

private theorem normalizedQuartic_neg_two (z : ℂ) : normalizedQuarticComposition (-2) z = 0 := by
  have hden : (4 : ℂ) + 2 * ((-2 : ℝ) : ℂ) = 0 := by norm_num
  simp only [normalizedQuarticComposition]
  rw [hden, div_zero]
