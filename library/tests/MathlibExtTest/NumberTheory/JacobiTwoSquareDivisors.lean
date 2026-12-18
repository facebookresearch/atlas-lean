/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JacobiTwoSquareDivisors

-- Pairs with a^2 + b^2 = 1: (±1, 0) and (0, ±1); the divisor 1 is congruent to 1 mod 4.
example : (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = ((1 : ℕ) : ℤ)} : ℤ) = 4 := by
  have h := MetaMathlibExt.card_sq_add_sq_eq 1 (by norm_num)
  rw [h]
  decide +kernel

-- For n = 3 there are no representations: the divisor 3 is congruent to 3 mod 4.
example : (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = ((3 : ℕ) : ℤ)} : ℤ) = 0 := by
  have h := MetaMathlibExt.card_sq_add_sq_eq 3 (by norm_num)
  rw [h]
  decide +kernel

-- For n = 5 the divisors 1 and 5 are both congruent to 1 mod 4, giving 8 representations.
example : (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = ((5 : ℕ) : ℤ)} : ℤ) = 8 := by
  have h := MetaMathlibExt.card_sq_add_sq_eq 5 (by norm_num)
  rw [h]
  decide +kernel
