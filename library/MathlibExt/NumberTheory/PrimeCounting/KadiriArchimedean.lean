/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.KadiriDigammaBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bounds for the archimedean terms of the explicit formula
-/

@[expose] public section

namespace MetaMathlibExt.KadiriZeroFreeRegionRefined

open Complex Filter Topology

/-- The real number `Re (1 / (s - 1)) + Re (Γ'(s / 2 + 1) / Γ(s / 2 + 1)) / 2 - (log π) / 2`,
for a complex number `s`. -/
noncomputable def Q (s : ℂ) : ℝ := (1 / (s - 1)).re +
  (deriv Gamma (s / 2 + 1) / Gamma (s / 2 + 1)).re / 2 - Real.log Real.pi / 2

private theorem digamma_diff (x : ℝ) (hx : 0 ≤ x) :
    HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1.5) - 1 / ((j : ℝ) + 1.5 + x / 2))
      ((digamma ((1.5 + x / 2 : ℝ) : ℂ)).re - (digamma ((1.5 : ℝ) : ℂ)).re) := by
  have hh (z : ℝ) (hz : 1 < z) := Complex.hasSum_re (hasSum_digamma_series z hz)
  have h := (hh (1.5 + x / 2) (by linarith)).sub (hh 1.5 (by norm_num))
  rw [add_re, add_re, add_sub_add_right_eq_sub] at h
  refine h.congr_fun fun n => ?_
  simp only [digammaSeriesTerm, sub_re, sub_sub_sub_cancel_left, ← ofReal_natCast,
    ← ofReal_add, ← ofReal_one, ← ofReal_div, ofReal_re, add_assoc]

private theorem slope_sum : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1.5) ^ 2) s := by
  let f (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1.5) ^ 2
  have hs : Summable f := Real.summable_one_div_add_nat_succ_sq.of_nonneg_of_le
    (fun n => by dsimp [f]; positivity) (fun n => by
      dsimp [f]; gcongr; norm_num)
  refine ⟨_, tsum_nonneg (fun n => by dsimp [f]; positivity), ?_, hs.hasSum⟩
  refine le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  let g (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have h (j : ℕ) : f j ≤ g j - g (j + 1) := by
    dsimp [f, g]; push_cast
    field_simp
    linarith
  refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
  rw [Finset.sum_range_sub' g]
  have he : 0 ≤ g n := by dsimp [g]; positivity
  linarith [show g 0 = 1 by norm_num [g]]

private theorem digamma_tangent : ∃ s : ℝ, 0 ≤ s ∧ ∀ x : ℝ, 0 ≤ x →
    let d := (digamma ((1.5 + x / 2 : ℝ) : ℂ)).re - (digamma ((1.5 : ℝ) : ℂ)).re
    d ≤ s * x / 2 ∧ s * x / 2 - x ^ 2 / 6 ≤ d := by
  obtain ⟨s, hs, hs', h⟩ := slope_sum
  refine ⟨s, hs, fun x hx => ?_⟩
  have h₁ (a : ℝ) (ha : 1.5 ≤ a) : 1 / a - 1 / (a + x / 2) ≤ 1 / a ^ 2 * (x / 2) := by
    have ha' : 0 < a := by linarith
    field_simp
    nlinarith [sq_nonneg x]
  have h₂ (a : ℝ) (ha : 1.5 ≤ a) :
      1 / a ^ 2 * (x / 2 - x ^ 2 / 6) ≤ 1 / a - 1 / (a + x / 2) := by
    have ha' : 0 < a := by linarith
    field_simp
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 2 * a + x - 3 by linarith)]
  have h' := digamma_diff x hx
  have hu := hasSum_le (fun n : ℕ => h₁ (n + 1.5) (by simp)) h' (h.mul_right (x / 2))
  have hl := hasSum_le (fun n : ℕ => h₂ (n + 1.5) (by simp)) (h.mul_right (x / 2 - x ^ 2 / 6)) h'
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_right hs' (sq_nonneg x)]⟩

private theorem log_pi : 1.1 ≤ Real.log Real.pi := by
  have h := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos)
  rw [Real.log_div (by norm_num) Real.pi_ne_zero, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.log_pow, Nat.cast_two] at h
  have h' : 4 / Real.pi ≤ 1.28 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]
  linarith [Real.log_two_gt_d9]

/-- There are real numbers `a ≤ -0.3` and `s ≥ 0` such that, for every real `x > 0`,
`a + s x - x ^ 2 / 12 ≤ Q (1 + x) - 1 / x ≤ a + s x`. -/
theorem Q_tangent : ∃ a s : ℝ, a ≤ -0.3 ∧ 0 ≤ s ∧ ∀ x : ℝ, 0 < x →
    let v := Q ((1 + x : ℝ) : ℂ) - 1 / x
    v ≤ a + s * x ∧ a + s * x - x ^ 2 / 12 ≤ v := by
  obtain ⟨s, hs, h⟩ := digamma_tangent
  let d := (digamma ((1.5 : ℝ) : ℂ)).re
  have hd : d ≤ 0.5 := (re_digamma_real_le_log (by norm_num : (1 : ℝ) < 1.5)).trans
    ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
  refine ⟨d / 2 - Real.log Real.pi / 2, s / 4, by linarith [log_pi], by positivity,
    fun x hx => ?_⟩
  have hh := h x hx.le
  dsimp only [d] at *
  rw [Q, show ((1 + x : ℝ) : ℂ) - 1 = x by push_cast; ring,
    show ((1 + x : ℝ) : ℂ) / 2 + 1 = ((1.5 + x / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_one, ← ofReal_div, ofReal_re, ← logDeriv_apply, ← digamma_def]
  constructor <;> linarith [hh.1, hh.2]

/-- The real number `(log T - log 2 - log π) / 2`, for a real number `T`. -/
noncomputable def mainLog (T : ℝ) := (Real.log T - Real.log 2 - Real.log Real.pi) / 2

/-- The real number `x + (3 + x) ^ 2 / 4`, for a real number `x`. -/
noncomputable def errTerm (x : ℝ) := x + (3 + x) ^ 2 / 4

/-- For real `x > 0` and `T > 0`, the difference `Q (1 + x + T I) - mainLog T`, with `I` the
imaginary unit, is at least `-1 / (T + 2)` and at most `1 / (T + 2) + errTerm x / T ^ 2`. -/
theorem Q_errors {x T : ℝ} (hx : 0 < x) (ht : 0 < T) :
    let v := Q (((1 + x : ℝ) : ℂ) + T * I) - mainLog T;
    -(1 / (T + 2)) ≤ v ∧ v ≤ 1 / (T + 2) + errTerm x / T ^ 2 := by
  let z := (((1 + x : ℝ) : ℂ) + T * I) / 2 + 1
  have hr : z.re = (3 + x) / 2 := by simp [z]; ring
  have hi : z.im = T / 2 := by simp [z]
  have ht' : 0 < T / 2 := by positivity
  have hz : T / 2 ≤ ‖z‖ := hi ▸ im_le_norm z
  have hu := abs_le.mp (abs_re_digamma_sub_log_norm_le (z := z) (by linarith))
  have he : 1 / (z.re + |z.im| - 1 / 2) ≤ 2 / (T + 2) := by
    rw [hr, hi, abs_of_pos ht', div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hlo := Real.log_le_log ht' hz
  rw [Real.log_div ht.ne' two_ne_zero] at hlo
  have hzp := ht'.trans_le hz
  have hlog := Real.log_le_sub_one_of_pos (div_pos (pow_pos (ht'.trans_le hz) 2) (pow_pos ht' 2))
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_two,
    Real.log_div ht.ne' two_ne_zero, Complex.sq_norm, normSq_apply, hr, hi,
    show ((3 + x) / 2 * ((3 + x) / 2) + T / 2 * (T / 2)) / (T / 2) ^ 2 - 1 =
      (3 + x) ^ 2 / T ^ 2 by field_simp; ring] at hlog
  have hq : x / (x * x + T * T) ≤ x / T ^ 2 := by
    gcongr; nlinarith
  have hq' : 0 ≤ x / (x * x + T * T) := by positivity
  have hp : (1 / (((1 + x : ℝ) : ℂ) + T * I - 1)).re = x / (x * x + T * T) := by
    rw [one_div, inv_re, normSq_apply]; simp
  dsimp only [Q, mainLog, errTerm]
  rw [hp, ← logDeriv_apply, ← digamma_def]
  rw [show (x + (3 + x) ^ 2 / 4) / T ^ 2 = x / T ^ 2 + ((3 + x) ^ 2 / T ^ 2) / 4 by ring]
  rw [show 2 / (T + 2) = 2 * (1 / (T + 2)) by ring] at he
  dsimp only [z] at hu he hlo hlog
  constructor <;> linarith only [hu.1, hu.2, he, hlo, hlog, hq, hq']

/-- For every real `T`, `mainLog T ≤ (log T) / 2 - 0.89`. -/
theorem mainLog_le (T : ℝ) : mainLog T ≤ Real.log T / 2 - 0.89 := by
  unfold mainLog; linarith [log_pi, Real.log_two_gt_d9]

end MetaMathlibExt.KadiriZeroFreeRegionRefined
