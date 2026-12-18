/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareSumsPowersThree

-- Both infinite families give solutions; the second has different exponents.
example (k : ℕ) : 3 * 3 ^ (2 * k) + 3 ^ (2 * k) = (2 * 3 ^ k) ^ 2 :=
  (Nat.three_mul_pow_add_three_pow_eq_sq_iff ..).mpr ⟨k, Or.inl rfl⟩

example (k : ℕ) : 3 * 3 ^ (2 * k + 1) + 3 ^ (2 * k + 3) = (2 * 3 ^ (k + 1)) ^ 2 :=
  (Nat.three_mul_pow_add_three_pow_eq_sq_iff ..).mpr ⟨k, Or.inr rfl⟩
