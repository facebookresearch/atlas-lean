/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosProblem851
import MathlibExt.NumberTheory.ErdosProblem851.BrunBlock
import MathlibExt.NumberTheory.ErdosProblem851.ShiftSieve
import Mathlib.Tactic

/-! # Tests for Romanoff and almost-prime representations -/

open MathlibExt.NumberTheory.ErdosProblem851Wanted
open MathlibExt.NumberTheory.Romanoff

-- Exponents start at zero, and the zero summand has no prime factors.
example : Representable 0 1 := ⟨0, 0, rfl, by simp [HasAtMostRPrimeFactors]⟩
example : ¬ PrimeRepresentable 2 := by
  rintro ⟨k, p, he, hp⟩
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpp := hp.two_le
  omega
example : PrimeRepresentable 17 := ⟨2, 13, rfl, by decide⟩

-- Repeated factors count once; twelve has exactly two distinct prime divisors.
example : HasAtMostRPrimeFactors 64 1 := by
  rw [HasAtMostRPrimeFactors, show 64 = 2 ^ 6 by decide,
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two]
  decide

private theorem twelve : (12 : ℕ).primeFactors = {2, 3} := by
  rw [show 12 = 2 ^ 2 * 3 by decide, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two, Nat.prime_three.primeFactors]
  decide

example : HasAtMostRPrimeFactors 12 2 ∧ ¬ HasAtMostRPrimeFactors 12 1 := by
  simp only [HasAtMostRPrimeFactors, twelve]; decide
example : Representable 2 20 := ⟨3, 12, rfl, by simp only [HasAtMostRPrimeFactors, twelve]; decide⟩

-- The lower cutoff is strict, and the correction omits prime factors at or below it.
example : sievePrimes 3 2 = {5, 7, 11, 13} := by decide
example : correction 3 15 = 5 / 4 := by
  have h : (15 : ℕ).primeFactors = {3, 5} := by
    rw [show 15 = 3 * 5 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_three.primeFactors, (by decide : Nat.Prime 5).primeFactors]
    decide
  rw [correction, h, show ({3, 5} : Finset ℕ).filter (3 < ·) = {5} by decide]
  norm_num

-- On three hits the first truncation is 1 − 3 and the second restores the three pairs.
open MathlibExt.NumberTheory.Brun in
example : trunc (Finset.range 3) 1 (fun _ ↦ 1) = -2 ∧
    trunc (Finset.range 3) 2 (fun _ ↦ 1) = 1 := by
  let value (k : ℕ) : ℤ := ∑ t ∈ (Finset.range 3).powerset with t.card ≤ k, (-1) ^ t.card
  have h (k : ℕ) : trunc (Finset.range 3) k (fun _ ↦ 1) = (value k : ℝ) := by
    simp [trunc_eq_sum, value]
  rw [h, h]
  exact_mod_cast (show value 1 = -2 ∧ value 2 = 1 by decide)

example : 0 < Set.lowerDensity {m | PrimeRepresentable m} := Statement_holds.1
example : ∃ r, 1 - (1 / 10 : ℝ) ≤ Set.lowerDensity {m | Representable r m} :=
  Statement_holds.2 _ (by norm_num)
