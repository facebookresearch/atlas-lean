/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The digamma function on the line `Re s = -3/2`

For every real `t`, the digamma function satisfies `‖ψ(-3/2 + i t)‖ ≤ log (|t| + 2) + 8`
(`norm_digamma_neg_three_halves`).
-/

namespace MetaMathlibExt

open Real Filter Topology

private lemma norm_reciprocal_diff {w : ℂ} (hw : 0 < w.re) (j : ℕ) :
    ‖1 / ((j : ℂ) + 1) - 1 / ((j : ℂ) + (w + 1))‖ =
      ‖w‖ / ((j + 1 : ℝ) * ‖(j : ℂ) + (w + 1)‖) := by
  have h1 : (j : ℂ) + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have h2 : (j : ℂ) + (w + 1) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hc : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
    rw [show (j : ℂ) + 1 = ((↑j + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [div_sub_div _ _ h1 h2, one_mul, mul_one, show (j : ℂ) + (w + 1) - (j + 1) = w by ring,
    norm_div, norm_mul, hc]

private lemma digamma_head_le {w : ℂ} (hw : 0 < w.re) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, (1 / ((j : ℂ) + 1) - 1 / ((j : ℂ) + (w + 1)))‖ ≤ harmonic N := by
  refine (norm_sum_le _ _).trans ?_
  rw [harmonic, Rat.cast_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : 0 ≤ (j : ℝ) := by positivity
  have h : ‖w‖ ≤ ‖(j : ℂ) + (w + 1)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.add_im,
      Complex.natCast_im, Complex.one_im, add_zero, zero_add]
    nlinarith
  have hd : 0 < ‖(j : ℂ) + (w + 1)‖ := (hw.trans_le (Complex.re_le_norm _)).trans_le h
  rw [norm_reciprocal_diff hw, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add_one,
    ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hj]

private lemma digamma_tail_le {w : ℂ} (hw : 0 < w.re) {N : ℕ} (hN : ‖w‖ ≤ N) (k : ℕ) :
    ‖∑ j ∈ Finset.range k, (1 / ((↑(N + j) : ℂ) + 1) -
      1 / ((↑(N + j) : ℂ) + (w + 1)))‖ ≤ 1 := by
  let f (j : ℕ) := (N : ℝ) / ((N : ℝ) + j)
  have hN0 : 0 < (N : ℝ) := (hw.trans_le (Complex.re_le_norm _)).trans_le hN
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range k, (f j - f (j + 1)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h : (N : ℝ) + j ≤ ‖(↑(N + j) : ℂ) + (w + 1)‖ := by
        refine le_trans ?_ (Complex.re_le_norm _)
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Nat.cast_add]
        linarith
      rw [norm_reciprocal_diff hw, Nat.cast_add (R := ℝ)]
      calc
        _ ≤ N / (((N : ℝ) + j + 1) * ((N : ℝ) + j)) := by gcongr
        _ = f j - f (j + 1) := by
          unfold f
          rw [Nat.cast_add_one, ← add_assoc]
          field_simp
          ring
    _ = f 0 - f k := Finset.sum_range_sub' f k
    _ ≤ 1 := by
      have h0 : f 0 = 1 := by simp [f, hN0.ne']
      rw [h0]
      exact sub_le_self _ (by unfold f; positivity)

private lemma norm_digamma_series_le {w : ℂ} (hw : 0 < w.re) {N : ℕ} (hN : ‖w‖ ≤ N)
    (hs : HasSum (fun j : ℕ => 1 / ((j : ℂ) + 1) - 1 / ((j : ℂ) + (w + 1)))
      (Complex.digamma (w + 1) + eulerMascheroniConstant)) :
    ‖Complex.digamma (w + 1) + eulerMascheroniConstant‖ ≤ (harmonic N : ℝ) + 1 := by
  refine le_of_tendsto hs.tendsto_sum_nat.norm ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [Finset.sum_range_add]
  exact (norm_add_le _ _).trans (add_le_add (digamma_head_le hw N) (digamma_tail_le hw hN k))

private lemma norm_digamma_step {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) (hr : 1 / 2 ≤ |z.re|) :
    ‖Complex.digamma z‖ ≤ ‖Complex.digamma (z + 1)‖ + 2 := by
  have h : 1 / 2 ≤ ‖z‖ := hr.trans (Complex.abs_re_le_norm z)
  have hi : ‖z⁻¹‖ ≤ 2 := by
    rw [norm_inv, ← one_div, div_le_iff₀ (by linarith)]
    linarith
  calc
    _ = ‖Complex.digamma (z + 1) - z⁻¹‖ := by
      rw [Complex.digamma_apply_add_one z hz, add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl hi)

private lemma norm_digamma_positive {w : ℂ} (hw : 1 / 2 ≤ w.re) :
    ‖Complex.digamma w‖ ≤ log (|w.im| + w.re + 1) + 5 := by
  have hw0 : 0 < w.re := by linarith
  have hs := Complex.hasSum_digamma_series (w + 1) (by simpa)
  simp only [Complex.digammaSeriesTerm] at hs
  have hne (n : ℕ) : w ≠ -n := by
    intro he
    rw [he, Complex.neg_re, Complex.natCast_re] at hw0
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 := norm_digamma_step hne (by rw [abs_of_pos hw0]; exact hw)
  let N := ⌈‖w‖⌉₊
  have hN : ‖w‖ ≤ N := Nat.le_ceil _
  have hN0 : 0 < (N : ℝ) := (hw0.trans_le (Complex.re_le_norm _)).trans_le hN
  have hsum := norm_digamma_series_le hw0 hN hs
  have hN' : (N : ℝ) ≤ |w.im| + w.re + 1 := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos hw0] at h
    unfold N
    linarith [Nat.ceil_lt_add_one (norm_nonneg w)]
  have hγ : ‖(eulerMascheroniConstant : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [one_half_lt_eulerMascheroniConstant])]
    linarith [eulerMascheroniConstant_lt_two_thirds]
  have h2 := norm_sub_le (Complex.digamma (w + 1) + eulerMascheroniConstant)
    (eulerMascheroniConstant : ℂ)
  rw [add_sub_cancel_right] at h2
  linarith only [h1, hsum, h2, hγ, harmonic_le_one_add_log N, log_le_log hN0 hN']

/-- On the line `Re s = -3/2`, the digamma function at height `t` has norm
at most `log (|t| + 2) + 8`. -/
public theorem norm_digamma_neg_three_halves (t : ℝ) :
    ‖Complex.digamma (-3 / 2 + t * Complex.I)‖ ≤ Real.log (|t| + 2) + 8 := by
  let z : ℂ := -3 / 2 + t * Complex.I
  have hr : z.re = -3 / 2 := by simp [z]
  have hi : z.im = t := by simp [z]
  have h1 : (z + 1).re = -1 / 2 := by rw [Complex.add_re, hr, Complex.one_re]; ring
  have h2 : (z + 1 + 1).re = 1 / 2 := by rw [Complex.add_re, h1, Complex.one_re]; ring
  have hz (n : ℕ) : z ≠ -n := by
    intro h
    rw [h, Complex.neg_re, Complex.natCast_re] at hr
    have hn : (n : ℝ) ≤ 1 ∨ 2 ≤ (n : ℝ) := by
      exact_mod_cast (show n ≤ 1 ∨ 2 ≤ n by omega)
    rcases hn with h | h <;> linarith
  have hz1 (n : ℕ) : z + 1 ≠ -n := by
    intro h
    rw [h, Complex.neg_re, Complex.natCast_re] at h1
    have hn : (n : ℝ) = 0 ∨ 1 ≤ (n : ℝ) := by
      exact_mod_cast (show n = 0 ∨ 1 ≤ n by omega)
    rcases hn with h | h <;> linarith
  have hrec := norm_digamma_step hz1 (by rw [h1]; norm_num)
  have hmain := norm_digamma_positive (w := z + 1 + 1) h2.ge
  rw [h2, Complex.add_im, Complex.add_im, Complex.one_im, hi, add_zero, add_zero] at hmain
  have hlog := Real.log_le_log (by positivity : 0 < |t| + 1 / 2 + 1)
    (show |t| + 1 / 2 + 1 ≤ |t| + 2 by linarith)
  have hnorm : 1 ≤ ‖z‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm z)
    rw [hr]; norm_num
  have hinv : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hnorm
  have hleft := norm_sub_le (Complex.digamma (z + 1)) z⁻¹
  rw [Complex.digamma_apply_add_one z hz, add_sub_cancel_right] at hleft
  rw [← Complex.digamma_apply_add_one z hz] at hleft
  change ‖Complex.digamma z‖ ≤ _
  linarith only [hleft, hinv, hlog, hmain, hrec]

end MetaMathlibExt
