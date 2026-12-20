/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryDivisorPowerOfTwo
import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfect

open MetaMathlibExt

-- `90 = 2 * 3^2 * 5`. Wall's prime-power formula gives the factors `3`, `10`, and `6`.
-- Compute the sum without invoking the divisibility theorem.
private theorem sigmaBiunitary_ninety_value : sigmaBiunitary 90 = 180 := by
  have h2 := sigmaBiunitary_prime_pow_eq_mul_sum Nat.prime_two 1 (by decide)
  have h9 := sigmaBiunitary_prime_pow_eq_mul_sum Nat.prime_three 2 (by decide)
  have h5 := sigmaBiunitary_prime_pow_eq_mul_sum Nat.prime_five 1 (by decide)
  norm_num [Finset.sum_range_succ] at h2 h9 h5
  rw [show (90 : ℕ) = 2 * (3 ^ 2 * 5) by decide,
    sigmaBiunitary_mul_of_coprime (by decide : Nat.Coprime 2 (3 ^ 2 * 5)),
    sigmaBiunitary_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) 5)]
  norm_num [h2, h9, h5]

example : 4 ∣ sigmaBiunitary 90 ∧ ¬ 8 ∣ sigmaBiunitary 90 := by
  rw [sigmaBiunitary_ninety_value]
  decide

-- The exponent-zero case need not have an even divisor sum.
example : 2 ^ ((16 : ℕ).primeFactors.card - 1) ∣ sigmaBiunitary 16 ∧ ¬ 2 ∣ sigmaBiunitary 16 := by
  have hcard : (16 : ℕ).primeFactors.card = 1 := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide,
      Nat.primeFactors_prime_pow (k := 4) (by decide) Nat.prime_two, Finset.card_singleton]
  rw [hcard, sigmaBiunitary_sixteen]
  decide

-- Clients can derive the bound at 90 from the public statement and its prime factors.
example : 4 ∣ sigmaBiunitary 90 := by
  have hcard : (90 : ℕ).primeFactors.card = 3 := by
    rw [show (90 : ℕ) = 2 * (3 ^ 2 * 5) by decide,
      Nat.primeFactors_mul (a := 2) (b := 3 ^ 2 * 5) (by decide) (by decide),
      Nat.primeFactors_mul (a := 3 ^ 2) (b := 5) (by decide) (by decide),
      Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_three,
      Nat.prime_two.primeFactors, Nat.prime_five.primeFactors]
    decide
  simpa only [hcard, show (2 : ℕ) ^ (3 - 1) = 4 by decide] using
    two_pow_card_primeFactors_sub_one_dvd_sigmaBiunitary_of_even 90 (by decide) (by decide)
