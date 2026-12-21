/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTable.PrimePowerValuation

/-! # Tests for the prime-power valuation of a repetend base -/

open MetaMathlibExt

private theorem order_three_mod_49 : orderOf ((3 : ℕ) : ZMod (7 ^ 2)) = 6 * 7 ^ 1 := by
  rw [orderOf_eq_iff (by decide : 0 < 6 * 7 ^ 1)]
  decide

-- Booth–Horton, Example 11: base 3 has order 42 modulo 49, and `3 ^ 2 - 3 + 1 = 7`.
example : padicValNat 7 (3 ^ 2 - 3 + 1) = 1 := by
  exact padicValNat_sq_sub_add_one_of_orderOf_eq 7 2 1 3
    (by decide) (by decide) (by decide) (by decide) order_three_mod_49

-- Check both residues directly for Booth–Horton's base and for the additional prime `3`.
example : 3 ^ 13 % 7 = 3 ∧ 3 ^ 1 % 7 = 3 := by decide

example : 2 ^ 11 % 3 = 2 ∧ 2 ^ 5 % 3 = 2 := by decide

example : 3 ^ 13 ≡ 3 ^ 1 [MOD 7 ^ 1] := by
  exact pow_modEq_pow_of_modEq_six 7 2 1 3 13 1
    (by decide) (by decide) (by decide) order_three_mod_49 (by decide)

example : 2 ^ 11 ≡ 2 ^ 5 [MOD 3 ^ 1] := by
  have horder : orderOf ((2 : ℕ) : ZMod (3 ^ 3)) = 6 * 3 ^ 1 := by
    rw [orderOf_eq_iff (by decide : 0 < 6 * 3 ^ 1)]
    decide
  exact pow_modEq_pow_of_modEq_six 3 3 1 2 11 5 (by decide) (by decide) (by decide) horder
    (by decide)

-- For base 3, both descriptions of the CRT exponent give 26. Repeated squaring
-- gives 3 ^ 2 = 9, 3 ^ 8 ≡ 44 and 3 ^ 16 ≡ 25 modulo 49, so the residue is 2.
example : (26 ≡ 2 [MOD 6]) ∧ (26 * 3 ≡ 1 [MOD 7]) ∧
    ((26 : ℤ) ≡ 1 - 3 [ZMOD 7]) ∧ 3 ^ 26 % 49 = 2 := by decide

-- A higher modulus exercises the strict inequality `2 * j < i`.
example : 31 ^ 26 % 343 = 30 := by decide

example : 3 ^ 26 % 7 ^ 2 = 3 - 1 := by
  exact pow_mod_eq_sub_one_of_orderOf_eq 7 2 1 3 26 (by decide) (by decide)
    (by decide) (by decide) (by decide) order_three_mod_49 (by decide) (by decide)
    (Or.inl (by decide))

example : 31 ^ 26 % 7 ^ 3 = 31 - 1 := by
  have horder : orderOf ((31 : ℕ) : ZMod (7 ^ 3)) = 6 * 7 ^ 1 := by
    rw [orderOf_eq_iff (by decide : 0 < 6 * 7 ^ 1)]
    decide
  exact pow_mod_eq_sub_one_of_orderOf_eq 7 3 1 31 26 (by decide) (by decide)
    (by decide) (by decide) (by decide) horder (by decide) (by decide) (Or.inr (by decide))
