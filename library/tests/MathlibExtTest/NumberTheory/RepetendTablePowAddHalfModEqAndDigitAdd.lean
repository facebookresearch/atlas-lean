/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTablePowAddHalfModEqAndDigitAdd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-! # Tests for the half-period symmetry of the repetend of `1/n`

For `n = 7` and `b = 3`, the order of `3` modulo `7` is `6`, so the half period is `3`. The
remainders `3 ^ j % 7` run through `1, 3, 2, 6, 4, 5`, and `3 ^ 3 % 7 = 6 = 7 - 1`. In base `3`,
`1/7 = 0.(010212)`, so the digit sums half a period apart are `0 + 2 = 1 + 1 = 0 + 2 = 2`, the
digit at position `3`.
-/

namespace MathlibExtTest.NumberTheory.RepetendTablePowAddHalfModEqAndDigitAdd

open MetaMathlibExt

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private theorem orderOf_three : orderOf ((3 : ℕ) : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- At `j = 1` the remainder half a period later is `3 ^ 4 % 7 = 4 = 7 - 3`, and the digits
`r 1 = 1` and `r 4 = 1` add up to `r 3 = 2`. -/
example : 3 ^ (1 + 6 / 2) % 7 = 7 - 3 ^ 1 % 7 ∧
    3 ^ (1 + 1) / 7 % 3 + 3 ^ (1 + 6 / 2 + 1) / 7 % 3 = 3 ^ (6 / 2 + 1) / 7 % 3 :=
  pow_add_half_mod_eq_and_digit_add 7 6 3 1 (by decide) (by norm_num) (by norm_num) orderOf_three

/-- The digits of `1/7` in base `3` are `0, 1, 0, 2, 1, 2`. -/
example : (List.range 6).map (fun m => 3 ^ (m + 1) / 7 % 3) = [0, 1, 0, 2, 1, 2] := by decide

end MathlibExtTest.NumberTheory.RepetendTablePowAddHalfModEqAndDigitAdd
