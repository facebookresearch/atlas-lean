/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Padics.FactorialPrimePowerComparison
import Mathlib.Tactic.NormNum

open Nat

-- At n = 3, the parts are 2 and 3. Recover the bad-set witness from the comparison.
example : ∃ j : ℕ, j * 3 ≤ 3 ∧ 3 < (j + 1) * 2 :=
  (Nat.pow_factorization_factorial_le_pow_iff_exists
    Nat.prime_two Nat.prime_three (by decide)).1 (show (2 : ℕ) ^ (3 !).factorization 2 ≤
      3 ^ (3 !).factorization 3 by
    have h2 : Nat.log 2 3 < 2 := Nat.log_lt_of_lt_pow' (by decide) (by decide)
    have h3 : Nat.log 3 3 < 2 := Nat.log_lt_of_lt_pow' (by decide) (by decide)
    norm_num [Nat.factorization_factorial Nat.prime_two h2, Nat.factorization_factorial Nat.prime_three h3])

example : (2 : ℕ) ^ (3 !).factorization 2 ≤ 3 ^ (3 !).factorization 3 :=
  (Nat.pow_factorization_factorial_le_pow_iff_exists
    Nat.prime_two Nat.prime_three (by decide)).2 ⟨1, by decide, by decide⟩

example : (2 : ℕ) ^ (3 !).factorization 2 ≤ 3 ^ (3 !).factorization 3 := by
  simpa only [show 2 * (2 ⌈/⌉ ((3 : ℕ) - 2)) - 1 = 3 by decide] using
    Nat.pow_factorization_factorial_ceilDiv_sub_one_le Nat.prime_two Nat.prime_three (by decide)

-- For 2 and 3, the cutoff is the square boundary.
example : (3 : ℕ) ^ (4 !).factorization 3 < 2 ^ (4 !).factorization 2 :=
  Nat.pow_factorization_factorial_lt_of_mul_ceilDiv_le
    Nat.prime_two Nat.prime_three (by decide) (by decide)

example : (3 : ℕ) ^ (5 !).factorization 3 < 2 ^ (5 !).factorization 2 :=
  Nat.pow_factorization_factorial_lt_of_mul_ceilDiv_le
    Nat.prime_two Nat.prime_three (by decide) (by decide)

-- A strict comparison can also hold before the last bad value.
example : (3 : ℕ) ^ (2 !).factorization 3 < 2 ^ (2 !).factorization 2 := by
  by_contra! h
  obtain ⟨j, hlo, hhi⟩ := (Nat.pow_factorization_factorial_le_pow_iff_exists
    Nat.prime_two Nat.prime_three (by decide)).1 h
  omega

-- The two endpoints straddle the switch from finite computation to a valuation bound.
example : (3 : ℕ) ^ (15 !).factorization 3 < 2 ^ (15 !).factorization 2 :=
  Nat.pow_factorization_factorial_lt_of_sq_le Nat.prime_two Nat.prime_three (by decide) (by decide)

example : (3 : ℕ) ^ (16 !).factorization 3 < 2 ^ (16 !).factorization 2 :=
  Nat.pow_factorization_factorial_lt_of_sq_le Nat.prime_two Nat.prime_three (by decide) (by decide)

example : ¬ ∃ j : ℕ, j * 3 ≤ 4 ∧ 4 < (j + 1) * 2 :=
  fun h => (Nat.pow_factorization_factorial_lt_of_sq_le
    Nat.prime_two Nat.prime_three (by decide) (by decide)).not_ge
      ((Nat.pow_factorization_factorial_le_pow_iff_exists
        Nat.prime_two Nat.prime_three (by decide)).2 h)

-- For 3 and 5, the cutoff is strictly below the square.
example : (5 : ℕ) ^ (6 !).factorization 5 < 3 ^ (6 !).factorization 3 :=
  Nat.pow_factorization_factorial_lt_of_mul_ceilDiv_le
    Nat.prime_three (by decide) (by decide) (by decide)

example : (5 : ℕ) ^ (9 !).factorization 5 < 3 ^ (9 !).factorization 3 :=
  Nat.pow_factorization_factorial_lt_of_sq_le Nat.prime_three (by decide) (by decide) (by decide)

example : (5 : ℕ) ^ (18 !).factorization 5 < 3 ^ (18 !).factorization 3 :=
  Nat.pow_factorization_factorial_lt_of_mul_ceilDiv_le
    Nat.prime_three (by decide) (by decide) (by decide)

example : (3 : ℕ) ^ (5 !).factorization 3 ≤ 5 ^ (5 !).factorization 5 := by
  simpa only [show 3 * (3 ⌈/⌉ ((5 : ℕ) - 3)) - 1 = 5 by decide] using
    Nat.pow_factorization_factorial_ceilDiv_sub_one_le Nat.prime_three (by decide : Nat.Prime 5) (by decide)

example : ∃ j : ℕ, j * 5 ≤ 5 ∧ 5 < (j + 1) * 3 :=
  (Nat.pow_factorization_factorial_le_pow_iff_exists
    Nat.prime_three (by decide) (by decide)).1 (show (3 : ℕ) ^ (5 !).factorization 3 ≤
      5 ^ (5 !).factorization 5 by
    have h3 : Nat.log 3 5 < 2 := Nat.log_lt_of_lt_pow' (by decide) (by decide)
    have h5 : Nat.log 5 5 < 2 := Nat.log_lt_of_lt_pow' (by decide) (by decide)
    norm_num [Nat.factorization_factorial Nat.prime_three h3, Nat.factorization_factorial (by decide) h5])

example : (3 : ℕ) ^ (5 !).factorization 3 ≤ 5 ^ (5 !).factorization 5 :=
  (Nat.pow_factorization_factorial_le_pow_iff_exists
    Nat.prime_three (by decide) (by decide)).2 ⟨1, by decide, by decide⟩

-- The first interval includes 0!, where both parts are 1.
example : (2 : ℕ) ^ (0 !).factorization 2 ≤ 3 ^ (0 !).factorization 3 :=
  (Nat.pow_factorization_factorial_le_pow_iff_exists
    Nat.prime_two Nat.prime_three (by decide)).2 ⟨0, by decide, by decide⟩

-- The square-and-up statement covers 5, 7, and the general logarithmic branch.
example : (7 : ℕ) ^ (25 !).factorization 7 < 5 ^ (25 !).factorization 5 :=
  Nat.pow_factorization_factorial_lt_of_sq_le (by decide) (by decide) (by decide) (by decide)

example : (11 : ℕ) ^ (49 !).factorization 11 < 7 ^ (49 !).factorization 7 :=
  Nat.pow_factorization_factorial_lt_of_sq_le (by decide) (by decide) (by decide) (by decide)

example : (13 : ℕ) ^ (121 !).factorization 13 < 11 ^ (121 !).factorization 11 :=
  Nat.pow_factorization_factorial_lt_of_sq_le (by decide) (by decide) (by decide) (by decide)

-- Reversing the primes reverses strict dominance at the original cutoff.
example : ¬ ((2 : ℕ) ^ (4 !).factorization 2 < 3 ^ (4 !).factorization 3) :=
  (Nat.pow_factorization_factorial_lt_of_mul_ceilDiv_le
    Nat.prime_two Nat.prime_three (by decide) (by decide)).not_gt
