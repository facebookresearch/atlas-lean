/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTablePowModEqPowModAddOneOfCrt

/-!
# Tests for powers of `b ^ y % p ^ i` that differ by one

The base `3` has order `42 = 6 * 7` modulo `49 = 7 ^ 2`. The examples take each sign `f` with
`y ≡ 1` and `y ≡ 5` modulo `6`, and also an exponent `y = 7` divisible by `p`, with `d` and the
least `k` allowed by the statement, and one exponent `k` above the bound of the source for the
general form.
-/

namespace MathlibExtTest.NumberTheory.RepetendTablePowModEqPowModAddOneOfCrt

private theorem order_three : orderOf ((3 : ℕ) : ZMod (7 ^ 2)) = 6 * 7 ^ 1 := by
  rw [orderOf_eq_iff (by decide : 0 < 6 * 7 ^ 1)]
  decide

/-- `f = 1` and `y = 1`: `3 ^ 13 % 49 = 10 = 3 ^ 2 % 49 + 1`. -/
example : (3 ^ 1 % 7 ^ 2) ^ 13 % 7 ^ 2 = (3 ^ 1 % 7 ^ 2) ^ 2 % 7 ^ 2 + 1 :=
  MetaMathlibExt.pow_mod_eq_pow_mod_add_one_of_crt 7 2 1 3 1 2 13 1 (by decide) (by decide)
    (by decide) (by decide) order_three (Or.inl rfl) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- `f = 1` and `y = 5`. -/
example : (3 ^ 5 % 7 ^ 2) ^ 31 % 7 ^ 2 = (3 ^ 5 % 7 ^ 2) ^ 2 % 7 ^ 2 + 1 :=
  MetaMathlibExt.pow_mod_eq_pow_mod_add_one_of_crt 7 2 1 3 5 2 31 1 (by decide) (by decide)
    (by decide) (by decide) order_three (Or.inl rfl) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- `f = -1` and `y = 1`. -/
example : (3 ^ 1 % 7 ^ 2) ^ 41 % 7 ^ 2 = (3 ^ 1 % 7 ^ 2) ^ 4 % 7 ^ 2 + 1 :=
  MetaMathlibExt.pow_mod_eq_pow_mod_add_one_of_crt 7 2 1 3 1 4 41 (-1) (by decide) (by decide)
    (by decide) (by decide) order_three (Or.inr rfl) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- `f = -1` and `y = 5`. -/
example : (3 ^ 5 % 7 ^ 2) ^ 5 % 7 ^ 2 = (3 ^ 5 % 7 ^ 2) ^ 4 % 7 ^ 2 + 1 :=
  MetaMathlibExt.pow_mod_eq_pow_mod_add_one_of_crt 7 2 1 3 5 4 5 (-1) (by decide) (by decide)
    (by decide) (by decide) order_three (Or.inr rfl) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- An exponent `y = 7` divisible by `p`: then `3 ^ 7 % 49` has order `6` only. -/
example : (3 ^ 7 % 7 ^ 2) ^ 13 % 7 ^ 2 = (3 ^ 7 % 7 ^ 2) ^ 2 % 7 ^ 2 + 1 :=
  MetaMathlibExt.pow_mod_eq_pow_mod_add_one_of_crt 7 2 1 3 7 2 13 1 (by decide) (by decide)
    (by decide) (by decide) order_three (Or.inl rfl) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The general form allows `k ≥ 6 * p ^ j`: here `k = 55 = 13 + 42`. -/
example : (3 ^ 1 % 7 ^ 2) ^ 55 % 7 ^ 2 = (3 ^ 1 % 7 ^ 2) ^ 2 % 7 ^ 2 + 1 :=
  MetaMathlibExt.pow_mod_eq_pow_mod_add_one 7 2 1 3 1 2 55 1 (by decide) (by decide)
    (by decide) (by decide) order_three (Or.inl rfl) (by decide) (by decide) (by decide)
    (by decide)

end MathlibExtTest.NumberTheory.RepetendTablePowModEqPowModAddOneOfCrt
