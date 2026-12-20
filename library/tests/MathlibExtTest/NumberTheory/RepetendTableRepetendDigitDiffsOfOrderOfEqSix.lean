/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTableRepetendDigitDiffsOfOrderOfEqSix

/-!
# Tests for digit differences in the order-six repetend table

The theorem is instantiated at moduli seven, fourteen and twenty-six, covering
`t = 1` and both signs of `H` for `t = 2`.
-/

namespace MathlibExtTest.NumberTheory.RepetendTableRepetendDigitDiffsOfOrderOfEqSix

private def digit (c n i : ℕ) : ℤ := ((c ^ (i + 1) / n % c : ℕ) : ℤ)

private theorem ord7 : orderOf ((3 : ℕ) : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by decide : 0 < 6)]
  decide

private theorem ord14 : orderOf ((3 : ℕ) : ZMod 14) = 6 := by
  rw [orderOf_eq_iff (by decide : 0 < 6)]
  decide

private theorem ord26 : orderOf ((17 : ℕ) : ZMod 26) = 6 := by
  rw [orderOf_eq_iff (by decide : 0 < 6)]
  decide

example : (digit 5 7 0 - digit 3 7 0 = 0) ∧ (digit 5 7 5 - digit 3 7 5 = 0) ∧
    (digit 5 7 2 - digit 3 7 2 = 7 - 3 - ((3 ^ 2 % 7 : ℕ) : ℤ)) ∧
    (digit 5 7 2 - digit 3 7 2 = 1 - 2 * 3 + 7 - (0 : ℤ)) ∧
    (7 * (digit 5 7 1 - digit 3 7 1) = (7 - 0) * (digit 5 7 2 - digit 3 7 2)) ∧
    (digit 5 7 3 - digit 3 7 3 = digit 5 7 2 - digit 3 7 2) ∧
    (7 * (digit 5 7 4 - digit 3 7 4) = 0 * (digit 5 7 2 - digit 3 7 2)) := by
  have h := MetaMathlibExt.repetend_digit_diffs_of_orderOf_eq_six 7 1 1 3
    (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) ord7
  exact h

example : (digit 5 14 0 - digit 3 14 0 = 0) ∧ (digit 5 14 5 - digit 3 14 5 = 0) ∧
    (digit 5 14 2 - digit 3 14 2 = 14 - 3 - ((3 ^ 2 % 14 : ℕ) : ℤ)) ∧
    (digit 5 14 2 - digit 3 14 2 = 1 - 2 * 3 + 14 - (7 : ℤ)) ∧
    (14 * (digit 5 14 1 - digit 3 14 1) = (14 - 7) * (digit 5 14 2 - digit 3 14 2)) ∧
    (digit 5 14 3 - digit 3 14 3 = digit 5 14 2 - digit 3 14 2) ∧
    (14 * (digit 5 14 4 - digit 3 14 4) = 7 * (digit 5 14 2 - digit 3 14 2)) := by
  have h := MetaMathlibExt.repetend_digit_diffs_of_orderOf_eq_six 7 1 2 3
    (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) ord14
  exact h

example : (digit 23 26 0 - digit 17 26 0 = 0) ∧ (digit 23 26 5 - digit 17 26 5 = 0) ∧
    (digit 23 26 2 - digit 17 26 2 = 26 - 17 - ((17 ^ 2 % 26 : ℕ) : ℤ)) ∧
    (digit 23 26 2 - digit 17 26 2 = 1 - 2 * 17 + 26 - (-13 : ℤ)) ∧
    (26 * (digit 23 26 1 - digit 17 26 1) =
      (26 - (-13 : ℤ)) * (digit 23 26 2 - digit 17 26 2)) ∧
    (digit 23 26 3 - digit 17 26 3 = digit 23 26 2 - digit 17 26 2) ∧
    (26 * (digit 23 26 4 - digit 17 26 4) = (-13) * (digit 23 26 2 - digit 17 26 2)) := by
  have h := MetaMathlibExt.repetend_digit_diffs_of_orderOf_eq_six 13 1 2 17
    (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) ord26
  exact h

end MathlibExtTest.NumberTheory.RepetendTableRepetendDigitDiffsOfOrderOfEqSix
