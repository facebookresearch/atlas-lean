/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.StrictStirlingCorrection

/-! # Tests for the strict factorial enclosure -/

namespace MathlibExtTest.StrictStirlingCorrection

open Real MetaMathlibExt

-- Both endpoints are open already at n = 1, where they are separated by 1/156.
example : 1 / 13 < stirlingRemainder 1 ∧ stirlingRemainder 1 < 1 / 12 := by
  have h := stirlingRemainder_strict_bounds 1 (by decide)
  norm_num at h ⊢
  exact h

-- A concrete multiplicative check, without assuming any factorial approximation in the test.
example : √(4 * π) * (2 / exp 1) ^ 2 * exp (1 / 25) < 2 ∧
    2 < √(4 * π) * (2 / exp 1) ^ 2 * exp (1 / 24) := by
  have h := factorial_strict_stirling_bounds 2 (by decide)
  norm_num [Nat.factorial, show 2 * π * 2 = 4 * π by ring] at h ⊢
  exact h

-- The coefficient 1/12 is approached from below, with explicit strict relative error.
example (n : ℕ) (hn : 0 < n) : 0 < 1 - 12 * n * stirlingRemainder n ∧
    1 - 12 * n * stirlingRemainder n < 1 / (12 * n + 1) := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hl, hu⟩ := stirlingRemainder_strict_bounds n hn
  rw [lt_div_iff₀ (by positivity)] at hu
  rw [div_lt_iff₀ (by positivity)] at hl
  constructor
  · nlinarith
  · apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith [mul_lt_mul_of_pos_left hl hp]

example : |stirlingRemainder 1 - (1 / 13 + 1 / 12) / 2| < 1 / 312 := by
  convert stirlingRemainder_midpoint_error 1 (by decide) using 1 <;> norm_num

end MathlibExtTest.StrictStirlingCorrection
