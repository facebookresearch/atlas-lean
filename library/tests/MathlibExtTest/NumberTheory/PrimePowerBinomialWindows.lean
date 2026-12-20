/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimePowerBinomialWindows

-- The coefficient 15 is divisible by 3, but its unit part is 5 modulo 9.
example : Nat.factorialWindow 3 2 2 6 * (Nat.factorialWindow 3 2 2 2)⁻¹ *
    (Nat.factorialWindow 3 2 2 4)⁻¹ = 5 := by
  rw [← Nat.binomial_unit_windows Nat.prime_three (by decide) 2 4 2 (by decide)]
  rw [show Nat.choose (2+4) 2 = 3^1*5 by decide, Nat.ordCompl_self_pow_mul 5 1 Nat.prime_three,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd 5 Nat.prime_three).mpr (Or.inr (by decide))]
  rfl

#print axioms Nat.binomial_unit_windows
