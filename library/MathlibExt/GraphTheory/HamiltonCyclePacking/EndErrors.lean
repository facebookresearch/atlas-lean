/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.EndLaw

import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking
import Mathlib.Tactic

/-!
# Error terms for packing the complement of a thinning
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Filter

private theorem gapError_small {n : ℕ} {l ε : ℝ} (hl : 1 ≤ l) (hn : Real.exp l = n) (hε : 0 < ε)
    (h : 256 / ε * l ^ 1608 ≤ Real.exp (1 / 16 * l)) : gapError n l ≤ ε / 4 := by
  have hl0 : 0 < l := by linarith
  have hn0 : (0 : ℝ) < n := (Real.exp_pos _).trans_eq hn
  have h1 := one_le_pow₀ hl (n := 402)
  have h2 := one_le_pow₀ hl (n := 1608)
  have hm : (l ^ 402 + 1) ^ 4 ≤ 16 * l ^ 1608 := by
    calc (l ^ 402 + 1) ^ 4 ≤ (2 * l ^ 402) ^ 4 := by gcongr; linarith
      _ = _ := by ring
  have h' : 16 * l ^ 1608 ≤ ε / 16 * Real.exp (1 / 16 * l) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h
    linarith
  have h3 : (l ^ 402 + 1) / (n * Real.exp (-(15 / 16 * l))) ≤ ε / 16 := by
    rw [div_le_iff₀ (by positivity), ← hn, ← Real.exp_add, show l + -(15 / 16 * l) =
      1 / 16 * l by ring]
    linarith [pow_le_pow_right₀ hl (by norm_num : 402 ≤ 1608)]
  have h4 : n * ((l ^ 402 + 1) ^ 4 * Real.exp (-(7 / 8 * l)) ^ 2) ≤ ε / 16 := by
    rw [← hn, ← Real.exp_nat_mul, show Real.exp l * ((l ^ 402 + 1) ^ 4 *
      Real.exp (↑(2 : ℕ) * -(7 / 8 * l))) = (l ^ 402 + 1) ^ 4 * (Real.exp l *
        Real.exp (↑(2 : ℕ) * -(7 / 8 * l))) by ring, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right (hm.trans h') (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    push_cast; linarith
  have h5 : n * Real.exp (-(7 / 8 * l)) / Real.exp (l / 4) ≤ ε / 16 := by
    rw [← hn, ← Real.exp_add, ← Real.exp_sub, show l + -(7 / 8 * l) - l / 4 = -(l / 8) by ring,
      Real.exp_neg, ← one_div, div_le_iff₀ (by positivity)]
    refine le_trans (by linarith : 1 ≤ ε / 16 * Real.exp (1 / 16 * l)) ?_
    gcongr; linarith
  have h6 : n * Real.exp (1 - 10 * l) ≤ ε / 16 := by
    refine le_trans ?_ h5
    rw [← hn, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith)
  unfold gapError; linarith

private theorem layerError_small {n : ℕ} (hn : (100 : ℝ) ≤ n) : layerError n ≤ 100 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have he : Real.exp (-(n : ℝ)) ≤ 1 / (n : ℝ) ^ 3 := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by positivity) (by positivity)]
    have h1 := Real.pow_div_factorial_le_exp (n : ℝ) hn0.le 4
    norm_num [Nat.factorial] at h1
    have h2 := mul_le_mul_of_nonneg_right hn (pow_pos hn0 3).le
    linarith [pow_pos hn0 3]
  have h4 : 1 / (n : ℝ) ^ 4 ≤ 1 / (n : ℝ) ^ 3 := by gcongr <;> linarith
  unfold layerError
  calc _ ≤ n * (50 / (n : ℝ) ^ 3) + (30 / (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 3 +
        (n + 1) * (1 / (n : ℝ) ^ 3 + (1 / (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 3)) + 20 / (n : ℝ) ^ 3) := by
          gcongr
    _ ≤ _ := by field_simp; nlinarith

/-- For `ε > 0`, the sum of `ε / 2` and the degree, layer and gap error terms is eventually at most
`ε` when `l = log n`. -/
theorem end_errors {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ε / 2 + 1 / (n : ℝ) ^ 3 + (n * Real.exp (-(4 * Real.log n)) +
      (layerError n + gapError n (Real.log n))) ≤ ε := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (100 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1000 / ε), hL.eventually_ge_atTop 1,
    hL.eventually (eventually_pow_le_exp (256 / ε) 1608 (by norm_num : (0 : ℝ) < 1 / 16))]
    with n hn hnε hl h
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 := gapError_small hl (Real.exp_log hn0) hε h
  have h2 := layerError_small hn
  have h3 : (n : ℝ) * Real.exp (-(4 * Real.log n)) = 1 / (n : ℝ) ^ 3 := by
    rw [Real.exp_neg, show Real.exp (4 * Real.log n) = (n : ℝ) ^ 4 by
      rw [show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hn0]]
    field_simp
  have h4 : 1 / (n : ℝ) ^ 3 ≤ 1 / n := by gcongr; exact le_self_pow₀ (by linarith) (by norm_num)
  have h5 : 102 / (n : ℝ) ≤ ε / 4 := by
    rw [div_le_iff₀ hε] at hnε
    rw [div_le_iff₀ hn0]; linarith
  have h6 : 102 / (n : ℝ) = 100 / n + 2 * (1 / n) := by ring
  change gapError n (Real.log n) ≤ ε / 4 at h1
  linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
