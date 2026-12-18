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
