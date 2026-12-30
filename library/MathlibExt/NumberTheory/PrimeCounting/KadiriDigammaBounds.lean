/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# An explicit logarithmic bound for the digamma function in a right half-plane
-/

@[expose] public section

namespace MetaMathlibExt.KadiriZeroFreeRegionRefined

open Complex Filter Topology

private theorem log_norm_one_add {u : ℂ} (hu : 0 ≤ u.re) :
    |Real.log ‖1 + u‖ - u.re| ≤ ‖u‖ ^ 2 / 2 := by
  have hu' : 1 + u.re ≤ ‖1 + u‖ := by simpa using re_le_norm (1 + u)
  have hn : 0 < ‖1 + u‖ := by linarith
  rw [abs_le]
  constructor
  · have h₁ := (Real.le_log_one_add_of_nonneg hu).trans (Real.log_le_log (by linarith) hu')
    have h₂ : u.re - u.re ^ 2 / 2 ≤ 2 * u.re / (u.re + 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_nonneg hu 3]
    have h₃ : u.re ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]
      nlinarith [sq_nonneg u.im]
    linarith
  · have h := Real.log_le_sub_one_of_pos (pow_pos hn 2)
    rw [Real.log_pow, Nat.cast_two, Complex.sq_norm, normSq_apply, add_re, add_im, one_re,
      one_im] at h
    rw [Complex.sq_norm, normSq_apply]
    linarith

private theorem log_step {z : ℂ} (hz : 1 < z.re) :
    |Real.log ‖z + 1‖ - Real.log ‖z‖ - (1 / z).re| ≤
      1 / (z.re + |z.im| - 1 / 2) - 1 / (z.re + |z.im| + 1 / 2) := by
  have hz' : z ≠ 0 := by rintro rfl; norm_num at hz
  have hp := norm_pos_iff.mpr hz'
  have hzp : 0 < ‖z + 1‖ := by linarith [re_le_norm (z + 1), show (z + 1).re = z.re + 1 by simp]
  rw [← Real.log_div hzp.ne' hp.ne', ← norm_div, add_div, div_self hz', one_div]
  have hinv : 0 ≤ (z⁻¹).re := by
    rw [inv_re]
    exact div_nonneg (by linarith) (normSq_nonneg _)
  refine (log_norm_one_add hinv).trans ?_
  rw [norm_inv, inv_pow]
  have h₀ : 0 < z.re + |z.im| - 1 / 2 := by linarith [abs_nonneg z.im]
  have h₁ : 0 < z.re + |z.im| + 1 / 2 := by linarith
  rw [div_sub_div _ _ h₀.ne' h₁.ne', one_mul, mul_one, show
    z.re + |z.im| + 1 / 2 - (z.re + |z.im| - 1 / 2) = 1 by ring,
    inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (mul_pos h₀ h₁)]
  rw [Complex.sq_norm, normSq_apply]
  nlinarith [sq_nonneg (z.re - |z.im|), sq_abs z.im]

private theorem digamma_limit {z : ℂ} (hz : 1 < z.re) :
    Tendsto (fun n : ℕ => Real.log ‖(n : ℂ) + z‖ -
      ∑ j ∈ Finset.range n, (1 / ((j : ℂ) + z)).re) atTop (𝓝 (digamma z).re) := by
  have hlim : Tendsto (fun n : ℕ => Real.log ‖(n : ℂ) + z‖ - Real.log n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((Real.tendsto_log_comp_add_sub_log ‖z‖).comp tendsto_natCast_atTop_atTop) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      apply sub_nonneg.mpr
      refine Real.log_le_log (by positivity) ?_
      exact le_trans (by simp; linarith : (n : ℝ) ≤ ((n : ℂ) + z).re) (re_le_norm _)
    · filter_upwards with n
      change Real.log ‖(n : ℂ) + z‖ - Real.log n ≤ Real.log ((n : ℝ) + ‖z‖) - Real.log n
      refine sub_le_sub ?_ le_rfl
      have h : 0 < ‖(n : ℂ) + z‖ := lt_of_lt_of_le
        (by rw [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]) (re_le_norm _)
      exact Real.log_le_log h (by simpa using norm_add_le (n : ℂ) z)
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range n, (1 / ((j : ℂ) + 1)).re) = (harmonic n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, harmonic_succ]
      push_cast
      rw [one_div, show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
        ← ofReal_inv, ofReal_re]
  have h := ((Complex.hasSum_re (hasSum_digamma_series z hz)).tendsto_sum_nat.sub
    Real.tendsto_harmonic_sub_log).add hlim
  rw [add_re, ofReal_re, add_sub_cancel_right, add_zero] at h
  refine h.congr fun n => ?_
  simp only [digammaSeriesTerm, sub_re, Finset.sum_sub_distrib, hsum]
  ring

/-- For `Re z > 1`, the real part of `Γ'/Γ(z)` differs from `log ‖z‖` by at most
`1 / (Re z + |Im z| - 1/2)`. -/
theorem abs_re_digamma_sub_log_norm_le {z : ℂ} (hz : 1 < z.re) :
    |(digamma z).re - Real.log ‖z‖| ≤ 1 / (z.re + |z.im| - 1 / 2) := by
  refine le_of_tendsto ((digamma_limit hz).sub_const (Real.log ‖z‖)).abs ?_
  let A (n : ℕ) := Real.log ‖(n : ℂ) + z‖
  let B (n : ℕ) := 1 / ((n : ℝ) + z.re + |z.im| - 1 / 2)
  have hstep (j : ℕ) : |A (j + 1) - A j - (1 / ((j : ℂ) + z)).re| ≤ B j - B (j + 1) := by
    have h := log_step (z := (j : ℂ) + z) (by
      rw [add_re, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) j])
    simp only [A, B, Nat.cast_add, Nat.cast_one, add_right_comm (j : ℂ) 1 z,
      show (j : ℝ) + 1 + z.re + |z.im| - 1 / 2 = (j : ℝ) + z.re + |z.im| + 1 / 2 by ring]
    simpa only [add_re, natCast_re, add_im, natCast_im, zero_add] using h
  filter_upwards with n
  have htotal := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.range n) (fun j _ => hstep j))
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub A, Finset.sum_range_sub' B] at htotal
  have hb : 0 ≤ B n := by
    dsimp [B]
    exact one_div_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg z.im])
  have h := htotal.trans (sub_le_self _ hb)
  rw [sub_right_comm] at h
  simpa only [A, B, Nat.cast_zero, zero_add] using h

/-- At a real argument bigger than one, the real part of the digamma function does not exceed
the natural logarithm. -/
theorem re_digamma_real_le_log {x : ℝ} (hx : 1 < x) : (digamma x).re ≤ Real.log x := by
  refine le_of_tendsto (digamma_limit (z := x) hx) (Eventually.of_forall fun n => ?_)
  have hx0 : 0 < x := by linarith
  have hs : Real.log (n + x) - Real.log x ≤ ∑ j ∈ Finset.range n, (1 / ((j : ℂ) + x)).re := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : 0 < (n : ℝ) + x := by positivity
      have he := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (n : ℝ) + 1 + x) hn)
      rw [Real.log_div (by positivity) hn.ne', show ((n : ℝ) + 1 + x) / (n + x) - 1 =
        1 / (n + x) by field_simp; ring] at he
      rw [Finset.sum_range_succ, ← ofReal_natCast n, ← ofReal_add, ← ofReal_one, ← ofReal_div,
        ofReal_re, Nat.cast_succ, ofReal_one]
      linarith
  rw [← ofReal_natCast n, ← ofReal_add, Complex.norm_of_nonneg (by positivity)]
  linarith

end MetaMathlibExt.KadiriZeroFreeRegionRefined
