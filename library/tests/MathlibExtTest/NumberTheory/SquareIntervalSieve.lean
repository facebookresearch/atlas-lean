/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareIntervalSieve
import MathlibExt.NumberTheory.AlmostPrimesBetweenSquares
import MathlibExt.NumberTheory.DyadicPrimeReciprocal
import MathlibExt.NumberTheory.SquareInterval.Base
import MathlibExt.NumberTheory.SquareInterval.Costs
import MathlibExt.NumberTheory.SquareInterval.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Nat.SquareInterval

open Finset

-- Restate the result without the almost-prime predicate: multiplicity is list length.
example (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ m.primeFactorsList.length ≤ 3 := by
  obtain ⟨m, h₁, h₂, h₃⟩ := exists_isAtMostAlmostPrime_three n hn
  exact ⟨m, h₁, h₂, by simpa only [ArithmeticFunction.cardFactors_apply] using h₃.2⟩

-- Zero is not an admissible input: the interval has no integer in its interior.
example : ¬ ∃ m : ℕ, 0 ^ 2 < m ∧ m < (0 + 1) ^ 2 ∧ IsAtMostAlmostPrime 3 m := by
  rintro ⟨m, hl, hu, _⟩
  omega

-- Both sides of the change of finite sieves and the last finite interval.
example (n : ℕ) (hn : n ∈ ({1, 114211968, 114211969, 6369051672525771} : Finset ℕ)) :
    ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ IsAtMostAlmostPrime 3 m := by
  simp only [mem_insert, mem_singleton] at hn
  exact exists_isAtMostAlmostPrime_three_of_lt n (by omega) (by omega)

-- An interval beyond the finite certificate.
example : ∃ m : ℕ, 10 ^ 200 < m ∧ m < (10 ^ 100 + 1) ^ 2 ∧ IsAtMostAlmostPrime 3 m := by
  rw [show (10 : ℕ) ^ 200 = (10 ^ 100) ^ 2 by rw [← pow_mul]]
  exact exists_isAtMostAlmostPrime_three (10 ^ 100) (by decide)

-- Repeated factors count separately.
example : IsAtMostAlmostPrime 3 8 :=
  ⟨by decide, (ArithmeticFunction.cardFactors_apply_prime_pow (k := 3) Nat.prime_two).le⟩

example : ¬ IsAtMostAlmostPrime 3 16 := by
  intro h
  have he : ArithmeticFunction.cardFactors 16 = 4 :=
    ArithmeticFunction.cardFactors_apply_prime_pow (k := 4) Nat.prime_two
  exact absurd (he ▸ h.2 : 4 ≤ (3 : ℕ)) (by decide)

-- The later, larger rate also raises the price of the first block and the initial two units.
example : dyadicCost (fun i => if i = 0 then 2 else 5) 2 0 = 20 := by decide

-- The right endpoint is included and the left is not. Increasing the cutoff removes 11.
example : 11 ∈ rough 10 1 10 ∧ 11 ∉ rough 11 1 10 ∧ 11 ∉ rough 10 1 11 := by
  norm_num [rough, mem_filter, mem_Ioc]
  decide +kernel

example : height 11 > height 10 := by
  rw [height_succ_prime (by decide : (10 + 1).Prime)]
  norm_num
  linarith [height_pos 10]

-- A divisor exactly at the logarithmic cutoff carries no weight and is excluded.
example : 2 ∉ active (Real.log 2 / 0.84) 1 5 := by
  intro h
  have he := (mem_filter.mp h).2.2
  norm_num at he
  linarith

end Nat.SquareInterval
