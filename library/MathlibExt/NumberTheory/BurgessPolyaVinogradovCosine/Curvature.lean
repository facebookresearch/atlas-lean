/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BurgessPolyaVinogradovCosine.Truncation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform bounds near two ordinates of the zeta function

For `|t| ≥ 0.9`, the same cubic logarithmic bound on the second derivative holds when
`1 < Re s ≤ 1.1` and `Im s` is within `0.05` of `t` or `2t`. For `1 < Re s ≤ 1.01` and
`|Im s| ≤ 0.9`, we bound `‖ζ(s)‖ * ‖s - 1‖` above and below.
-/

open Real

namespace MetaMathlibExt.ZetaTruncation

private theorem norm_bound {s : ℂ} {v : ℝ} (hr : 1 < s.re) (hr' : s.re ≤ 1.1)
    (hv : |s.im| ≤ v + 0.05) (hv' : 1 ≤ v) : ‖s‖ ≤ 1.6 * v := by
  have h := Complex.sq_norm s
  rw [Complex.normSq_apply] at h
  nlinarith [sq_abs s.im, abs_nonneg s.im]

private theorem majorant {s : ℂ} (hr : 1 < s.re) (hr' : s.re ≤ 1.1)
    {N : ℕ} (hN : 1 ≤ N) (hv : |s.im| ≤ N + 0.05) {H w A : ℝ}
    (hH : log N ≤ H) (hw : 0 < w) (hw' : w ≤ |s.im|) (ha : 1 / (N : ℝ) ≤ A) :
    ‖deriv (deriv riemannZeta) s‖ ≤ H ^ 3 + (H ^ 2 / w + 2 * H / w ^ 2 + 2 / w ^ 3) +
      (2 * A * (H + 1) + 1.6 * (H ^ 2 + 2 * H + 2)) := by
  have hi : w ≤ ‖s - 1‖ := hw'.trans (by simpa using Complex.abs_im_le_norm (s - 1))
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < N := by linarith
  have hx := (div_le_iff₀ hn').mpr (norm_bound hr hr' hv hn)
  have hl := log_natCast_nonneg N
  have h0 : 0 ≤ H := hl.trans hH
  have hA : 0 ≤ A := le_trans (by positivity) ha
  apply (second hr hN).trans
  rw [add_div, show 2 * (log N + 1) / N = 2 * (1 / (N : ℝ)) * (log N + 1) by ring,
    mul_div_right_comm ‖s‖]
  gcongr

/-- For `|t| ≥ 0.9`, the second derivative of zeta is bounded by `(log (|t| + 3) + 2)³`
at points with real part in `(1,1.1]` within imaginary distance `0.05` of `t` or `2t`. -/
public theorem curvature {t : ℝ} (ht : 0.9 ≤ |t|) {s : ℂ} (hr : 1 < s.re) (hr' : s.re ≤ 1.1)
    (hi : |s.im - t| ≤ 0.05 ∨ |s.im - 2 * t| ≤ 0.05) :
    ‖deriv (deriv riemannZeta) s‖ ≤ (log (|t| + 3) + 2) ^ 3 := by
  have hd : 1.35 ≤ log (|t| + 3) := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3.9)
    rw [log_div (by norm_num) (by norm_num), log_four_eq] at hh
    exact le_trans (by linarith [log_two_gt_d9] : 1.35 ≤ log 3.9)
      (log_le_log (by norm_num) (by linarith))
  rcases hi with hi | hi
  · let N := ⌈|t|⌉₊
    have hn : |t| ≤ N := Nat.le_ceil _
    have hn' : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [h, Nat.cast_zero] at hn; linarith)
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn'
    have hm : log N ≤ log (|t| + 3) := log_le_log (by linarith) (by
      have hh : (N : ℝ) < |t| + 1 := Nat.ceil_lt_add_one (abs_nonneg t)
      linarith)
    have ha := abs_sub_abs_le_abs_sub s.im t
    have hb := abs_sub_abs_le_abs_sub t s.im
    rw [abs_sub_comm t] at hb
    refine (majorant hr hr' hn' (by linarith) hm (by norm_num : (0 : ℝ) < 0.85)
      (by linarith) (by simpa using one_div_le_one_div_of_le one_pos hN : 1 / (N : ℝ) ≤ 1)).trans ?_
    norm_num
    nlinarith only [hd]
  · let N := ⌈2 * |t|⌉₊
    have hn : 2 * |t| ≤ N := Nat.le_ceil _
    have hn' : 2 ≤ N := by
      by_contra! h
      have h' : (N : ℝ) ≤ 1 := by exact_mod_cast (show N ≤ 1 by omega)
      linarith
    have hN : (2 : ℝ) ≤ N := by exact_mod_cast hn'
    have hm : log N ≤ log (|t| + 3) + 0.7 := by
      have hh : (N : ℝ) < 2 * |t| + 1 := Nat.ceil_lt_add_one (by positivity)
      have hl := log_le_log (by linarith : (0 : ℝ) < N)
        (by linarith : (N : ℝ) ≤ (|t| + 3) * 2)
      rw [log_mul (by positivity) (by norm_num)] at hl
      linarith [log_two_lt_d9]
    have ha := abs_sub_abs_le_abs_sub s.im (2 * t)
    have hb := abs_sub_abs_le_abs_sub (2 * t) s.im
    rw [abs_sub_comm (2 * t)] at hb
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha hb
    have hn2 : 1 / (N : ℝ) ≤ 0.5 := by rw [div_le_iff₀ (by linarith)]; linarith
    refine (majorant hr hr' (show 1 ≤ N by omega) (by linarith) hm
      (by norm_num : (0 : ℝ) < 1.75) (by linarith) hn2).trans ?_
    norm_num
    nlinarith only [hd]

/-- For `1 < Re s ≤ 1.1` and `|Im s| ≥ 0.9`, we have `‖ζ(s)‖ ≤ log (|Im s| + 3) + 4`. -/
public theorem away {s : ℂ} (hr : 1 < s.re) (hr' : s.re ≤ 1.1) (ht : 0.9 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ log (|s.im| + 3) + 4 := by
  let N := ⌈|s.im|⌉₊
  have hn : |s.im| ≤ N := Nat.le_ceil _
  have hn' : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by intro h; rw [h, Nat.cast_zero] at hn; linarith)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn'
  have hm : log N ≤ log (|s.im| + 3) := log_le_log (by linarith) (by
    have hh : (N : ℝ) < |s.im| + 1 := Nat.ceil_lt_add_one (abs_nonneg _)
    linarith)
  have hw : 0.9 ≤ ‖s - 1‖ := ht.trans (by simpa using Complex.abs_im_le_norm (s - 1))
  have hb : ‖s‖ / N ≤ 1.6 := (div_le_iff₀ (by linarith)).mpr (norm_bound hr hr' (by linarith) hN)
  linarith [zeta hr hn', one_div_le_one_div_of_le (by norm_num) hw]

/-- For `1 < Re s ≤ 1.01` and `|Im s| ≤ 0.9`, the product `‖ζ(s)‖ * ‖s - 1‖` lies in
`[1/12, 3]`. -/
public theorem near {s : ℂ} (hr : 1 < s.re) (hr' : s.re ≤ 1.01) (ht : |s.im| ≤ 0.9) :
    1 / 12 ≤ ‖riemannZeta s‖ * ‖s - 1‖ ∧ ‖riemannZeta s‖ * ‖s - 1‖ ≤ 3 := by
  have hh := Complex.sq_norm (s - 1)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, sub_zero] at hh
  have hw : ‖s - 1‖ ≤ 0.91 := by nlinarith [abs_le.mp ht]
  have hs := Complex.sq_norm s
  rw [Complex.normSq_apply] at hs
  have hz : ‖s‖ ≤ 1.36 := by nlinarith [abs_le.mp ht]
  have hp : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => by simp [h] at hr))
  have hu := (norm_sub_norm_le _ _).trans (pole hr)
  have hl := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).le.trans (pole hr))
  rw [norm_div] at hu hl
  rw [sub_le_iff_le_add', div_le_iff₀ hp] at hl
  rw [sub_le_comm, le_div_iff₀ hp] at hu
  constructor <;> nlinarith [Complex.re_le_norm s]

end MetaMathlibExt.ZetaTruncation
