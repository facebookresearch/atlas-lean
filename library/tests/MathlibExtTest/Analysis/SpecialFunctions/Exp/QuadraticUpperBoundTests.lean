/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecialFunctions.Exp.QuadraticUpperBound

/-!
# Tests for the quadratic upper bound for the exponential on the unit interval

Both sides of `exp x ≤ 1 + x + (e - 2) x ^ 2` agree at the endpoints `x = 0` and `x = 1`, where
the bound applies, and at `x = 1 / 2` it gives `exp (1 / 2) ≤ 3 / 2 + (e - 2) / 4`.
-/

namespace QuadraticUpperBoundTests

/-- At `x = 0` the bound applies, and both sides equal `1`. -/
example : Real.exp 0 ≤ 1 + 0 + (Real.exp 1 - 2) * 0 ^ 2 ∧
    Real.exp 0 = 1 + 0 + (Real.exp 1 - 2) * 0 ^ 2 :=
  ⟨Real.exp_le_one_add_add_exp_one_sub_two_mul_sq le_rfl zero_le_one, by simp⟩

/-- At `x = 1` the bound applies, and both sides equal `e`. -/
example : Real.exp 1 ≤ 1 + 1 + (Real.exp 1 - 2) * 1 ^ 2 ∧
    Real.exp 1 = 1 + 1 + (Real.exp 1 - 2) * 1 ^ 2 :=
  ⟨Real.exp_le_one_add_add_exp_one_sub_two_mul_sq zero_le_one le_rfl, by ring⟩

/-- At `x = 1 / 2`, `exp (1 / 2) ≤ 3 / 2 + (e - 2) / 4`. -/
example : Real.exp (1 / 2) ≤ 3 / 2 + (Real.exp 1 - 2) / 4 := by
  have h := Real.exp_le_one_add_add_exp_one_sub_two_mul_sq (y := 1 / 2) (by norm_num) (by norm_num)
  linarith

end QuadraticUpperBoundTests
