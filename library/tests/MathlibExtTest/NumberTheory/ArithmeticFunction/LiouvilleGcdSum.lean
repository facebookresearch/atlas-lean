/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.LiouvilleGcdSum

open Finset ArithmeticFunction

example : liouvilleGcdSum 0 = 0 := ArithmeticFunction.map_zero

example : liouvilleGcdSum 1 = 1 := isMultiplicative_liouvilleGcdSum.map_one

example : liouvilleGcdSum (2 ^ 0) = 1 := by
  rw [liouvilleGcdSum_prime_pow Nat.prime_two, show Icc (1 : ℕ) 0 = ∅ by decide, sum_empty]
  norm_num

-- Compute directly from the divisor sum to check the weights independently.
example : liouvilleGcdSum 2 = 1 := by
  have hl : liouville 2 = -1 := by
    rw [liouville_apply (by decide), cardFactors_eq_one_iff_prime.mpr Nat.prime_two, pow_one]
  rw [liouvilleGcdSum_apply, show Nat.divisors 2 = {1, 2} by decide]
  norm_num [sum_insert, sum_singleton, liouville_apply_one, hl, Nat.gcd_comm]

example : liouvilleGcdSum 6 = liouvilleGcdSum 2 * liouvilleGcdSum 3 :=
  isMultiplicative_liouvilleGcdSum.map_mul_of_coprime (m := 2) (n := 3) (by decide)

-- The evaluated prime-power cases give a counterexample to complete multiplicativity.
example : liouvilleGcdSum 2 = 1 ∧ liouvilleGcdSum 4 = 3 / 2 ∧
    liouvilleGcdSum (2 * 2) ≠ liouvilleGcdSum 2 * liouvilleGcdSum 2 := by
  have htwo : liouvilleGcdSum 2 = 1 := by
    change liouvilleGcdSum (2 ^ 1) = _
    rw [liouvilleGcdSum_prime_pow Nat.prime_two, Icc_self, sum_singleton]
    norm_num
  have hfour : liouvilleGcdSum 4 = 3 / 2 := by
    change liouvilleGcdSum (2 ^ 2) = _
    rw [liouvilleGcdSum_prime_pow Nat.prime_two, show Icc 1 2 = {1, 2} by decide]
    norm_num [sum_insert, sum_singleton]
  refine ⟨htwo, hfour, ?_⟩
  change liouvilleGcdSum 4 ≠ _
  rw [hfour, htwo]
  norm_num
