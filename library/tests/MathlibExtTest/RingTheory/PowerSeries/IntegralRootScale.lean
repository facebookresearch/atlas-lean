/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.PowerSeries.IntegralRootScale

open IntegralRootScale

-- The least allowed degree is itself prime.
example : modulus 2 (by decide) = 4 := by
  rw [modulus, Nat.prime_two.primeFactors, Finset.prod_singleton]

-- The multiplier for 12 is 2 * 3, not 2 * 2 * 3.
example : modulus 12 (by decide) = 72 := by
  rw [(rules 12 (by decide)).2.1, show (12 : ℕ) = 2 ^ 2 * 3 by rfl,
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two, Nat.prime_three.primeFactors,
    Finset.singleton_union, Finset.prod_insert (by decide), Finset.prod_singleton]
  decide

-- For 8 the exponent of 2 increases from three to four. No factor of 5 appears.
example : (∏ q ∈ (8 : ℕ).primeFactors, q).factorization 2 = 1 ∧
    (modulus 8 (by decide)).factorization 2 = 4 ∧ (modulus 8 (by decide)).factorization 5 = 0 := by
  obtain ⟨mem, _, hprod, hfull⟩ := rules 8 (by decide)
  have h2 : (8 : ℕ).factorization 2 = 3 := Nat.factorization_pow_self (n := 3) Nat.prime_two
  have h5 : (8 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  simp only [hprod, hfull, mem, h2, h5]
  decide
