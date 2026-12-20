/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeRepunitPowerBase

-- In base 2² the length-two repunit is 5, so the exception is genuine.
example : ∃ j : ℕ, 2 = 2 ^ j := Nat.exists_eq_prime_pow_of_prime_repunit
  (b := 2) (p := 2) (k := 2) Nat.prime_two (by decide) (by decide) (by decide)

-- Exponent six has a prime factor different from two.
example : ¬ (∑ i ∈ Finset.range 2, ((2 : ℕ) ^ 6) ^ i).Prime := by
  intro h
  obtain ⟨j, hj⟩ := Nat.exists_eq_prime_pow_of_prime_repunit Nat.prime_two
    (by decide : 2 ≤ 2) (by decide : 2 ≤ 6) h
  have h3 : 3 ∣ 2 ^ j := hj ▸ (by decide : 3 ∣ 6)
  exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3)
