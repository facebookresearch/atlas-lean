/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LogTwoSeparation

/-! Regression tests for the effective separation of the multiples of `ln 2` from the integers. -/

open MetaMathlibExt.LogTwoSeparation

-- `ln 2` stays away from `1` by an explicit amount.
example : 1 / (2 : ℝ) ^ (1000 * (1 + 2) ^ 3) ≤ |Real.log 2 - 1| := by
  simpa using one_div_two_pow_le_abs_mul_log_two_sub 1 1 le_rfl (by norm_num)

-- `3 ln 2 ≈ 2.08` stays away from `2`.
example : 1 / (2 : ℝ) ^ (1000 * (3 + 2) ^ 3) ≤ |3 * Real.log 2 - 2| := by
  simpa using one_div_two_pow_le_abs_mul_log_two_sub 3 2 (by norm_num) (by norm_num)
