/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelDecomposableSetNcardLe
import Mathlib.Tactic

/-!
# Diagnostics for the nonextremal lunar level bound

Check the exact promoted statement, including zero degree and fractional deviation bounds.
-/

open MetaMathlibExt

example {b : ℕ} (hb : 2 ≤ b) (n : ℕ) {d : ℝ} (hd : 0 < d) :
    ((lunarLevelDecomposableSet b n \ lunarHoeffdingExtremalSet b n d).ncard : ℝ) ≤
      (n : ℝ) ^ (2 * d + 4) * (2 : ℝ) ^ (d / 2 - n / 3) * (b : ℝ) ^ (n + 1) :=
  lunarLevelDecomposableSet_diff_ncard_le hb n hd

example {b : ℕ} (hb : 2 ≤ b) :
    (lunarLevelDecomposableSet b 0 \ lunarHoeffdingExtremalSet b 0 (1 / 3)).ncard = 0 := by
  have h := lunarLevelDecomposableSet_diff_ncard_le hb 0 (d := 1 / 3) (by norm_num)
  have h' :
      ((lunarLevelDecomposableSet b 0 \ lunarHoeffdingExtremalSet b 0 (1 / 3)).ncard : ℝ) ≤ 0 := by
    simpa only [Nat.cast_zero,
      Real.zero_rpow (by norm_num : 2 * (1 / 3 : ℝ) + 4 ≠ 0), zero_mul] using h
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast h')

-- A cutoff below one allows only constant first factors, which are trivial.
-- For these parameters the numerical bound alone forces the count to vanish.
example :
    {h | h ∈ lunarDecomposableSet 2 2 \ lunarHoeffdingExtremalSet 2 2 5 ∧
      ∃ f g : Fin 3 → Fin 2, 2 ≤ lunarLevelCount 1 f ∧ 2 ≤ lunarLevelCount 1 g ∧
        (∀ k : Fin 3, (1 : ℝ) / 20000 < (k : ℝ) → (f k : ℕ) = 0) ∧
        maxMinMul (digitSeq f) (digitSeq g) = digitSeq h}.ncard = 0 := by
  have h := lunar_low_degree_factor_ncard_le (b := 2) le_rfl 2 (d := 5) (v := 1 / 20000)
    (by norm_num) (by norm_num)
  have hp : (2 : ℝ) ^ ((1 : ℝ) / 20000) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) / 20000 ≤ 1)
  have hpow : (2 : ℝ) ^ (2 * (5 : ℝ) + 3) = 8192 := by
    rw [show 2 * (5 : ℝ) + 3 = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  apply Nat.eq_zero_of_le_zero
  apply Nat.le_of_lt_succ
  have hlt := h.trans_lt (show _ < (1 : ℝ) from by
    push_cast
    rw [hpow, show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow]
    linarith)
  exact_mod_cast hlt

example (n : ℕ) : lunarDecomposableSet 2 n = lunarLevelDecomposableSet 2 n := rfl

example {b : ℕ} (hb : 2 ≤ b) :
    ((lunarDecomposableSet b 0 \ lunarLevelDecomposableSet b 0) \
      lunarHoeffdingExtremalSet b 0 (1 / 3)).ncard = 0 := by
  obtain ⟨C, _, hC⟩ := lunarIndecomposableLevel_diff_ncard_le hb
  have h := hC 0 (1 / 3) (1 / 2) (by norm_num) (by norm_num)
  simp only [Nat.cast_zero, Real.zero_rpow (by norm_num : 2 * (1 / 3 : ℝ) + 2 ≠ 0),
    zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero] at h
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast h)
