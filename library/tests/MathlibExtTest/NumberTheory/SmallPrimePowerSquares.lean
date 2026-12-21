/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmallPrimePowerSquares

-- The nontrivial positive-exponent solutions have different roots.
example : 2 ^ 4 + 3 ^ 2 = 5 ^ 2 :=
  (Nat.two_pow_add_three_pow_eq_sq_iff 4 2 5).mpr (Or.inr (Or.inr rfl))
example : 2 ^ 2 + 5 ^ 1 = 3 ^ 2 := (Nat.two_pow_add_five_pow_eq_sq_iff 2 1 3).mpr (Or.inr rfl)

-- In particular, 1 + 5^y never gives a square.
example (y z : ℕ) : 1 + 5 ^ y ≠ z ^ 2 := by
  intro h
  have H := (Nat.two_pow_add_five_pow_eq_sq_iff 0 y z).mp (by simpa using h)
  simp at H
