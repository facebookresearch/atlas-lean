/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Order.BigOperators.SumIcoPowBounds
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for bounds on sums of powers over integer intervals -/

namespace MathlibExtTest.Algebra.Order.BigOperators.SumIcoPowBounds

open Finset

-- `0 + 1 + ⋯ + 9 = 45 ≤ 10 ^ 2 / 2`, in `ℚ`.
example : ∑ v ∈ Ico (0 : ℕ) 10, (v : ℚ) ^ 1 ≤ 50 :=
  (sum_Ico_pow_le 0 10 1 (by norm_num)).trans (by norm_num)

-- `0 + 1 + 4 + ⋯ + 81 = 285 ≤ 10 ^ 3 / 3`, in `ℝ`.
example : ∑ v ∈ Ico (0 : ℕ) 10, (v : ℝ) ^ 2 ≤ 1000 / 3 :=
  (sum_Ico_pow_le 0 10 2 (by norm_num)).trans (by norm_num)

-- With step `1/4` on `[0, 1)`, the left sum of `t` is `3/8 ≤ 1/2 = ∫₀¹ t`.
example : (∑ v ∈ Ico (0 : ℕ) 4, ((v : ℝ) / ((4 : ℕ) : ℝ) - 0)) / ((4 : ℕ) : ℝ) ≤ (1 - 0) ^ 2 / 2 :=
  sum_Ico_div_sub_le 4 0 4 (by norm_num) (by norm_num)

-- With step `1/4` on `[0, 1)`, the left sum of `t ^ 2` is at most `∫₀¹ t ^ 2 = 1/3`.
example : (∑ v ∈ Ico (0 : ℕ) 4, (((v : ℚ) / ((4 : ℕ) : ℚ)) ^ 2 - 0 ^ 2)) / ((4 : ℕ) : ℚ) ≤
    (1 - 0) ^ 2 * (1 + 2 * 0) / 3 :=
  sum_Ico_div_sq_sub_le 4 0 4 le_rfl (by norm_num) (by norm_num)

-- An empty range, here `[5, 3)`, needs neither `a ≤ b` nor `0 < q`.
example (q : ℕ) (x0 B : ℝ) (ha : x0 ≤ ((5 : ℕ) : ℝ) / (q : ℝ)) (hb : ((3 : ℕ) : ℝ) / (q : ℝ) ≤ B) :
    (∑ v ∈ Ico (5 : ℕ) 3, ((v : ℝ) / q - x0)) / q ≤ (B - x0) ^ 2 / 2 :=
  sum_Ico_div_sub_le q 5 3 ha hb

end MathlibExtTest.Algebra.Order.BigOperators.SumIcoPowBounds
