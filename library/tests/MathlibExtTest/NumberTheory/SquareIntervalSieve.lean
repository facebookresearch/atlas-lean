/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareIntervalSieve
import MathlibExt.NumberTheory.DyadicPrimeReciprocal

namespace Nat.SquareInterval

open Finset

-- Zero is not an admissible input: the interval has no integer in its interior.
example : ¬ ∃ m : ℕ, 0 ^ 2 < m ∧ m < (0 + 1) ^ 2 ∧ IsAtMostAlmostPrime 3 m := by
  rintro ⟨m, hl, hu, _⟩
  omega

-- Both sides of the switch from the first sieve to the two-hit argument,
-- the largest n with n² ≤ 10³¹, and the final covered interval.
example (n : ℕ) (hn : n ∈ ({1, 114211968, 114211969, 3162277660168379,
    6369051672525771} : Finset ℕ)) :
    ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ IsAtMostAlmostPrime 3 m := by
  simp only [mem_insert, mem_singleton] at hn
  exact exists_isAtMostAlmostPrime_three_of_lt n (by omega) (by omega)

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

-- At X = 2⁸ the cutoff still allows the prime divisor 2; one step later it does not.
example : 256 ∈ sifted 15 256 := by
  refine mem_filter.mpr ⟨mem_Ioc.mpr (by decide), ?_⟩
  intro p hp
  exact Nat.pow_le_pow_left (prime_of_mem_primeFactors hp).two_le 8

example : 256 ∉ sifted 15 257 := by
  intro h
  have h₂ : 2 ∈ primeFactors 256 := mem_primeFactors.mpr ⟨prime_two, by decide, by decide⟩
  exact absurd ((mem_filter.mp h).2 2 h₂) (by decide)

example : 2 ∈ middle 256 := by
  refine mem_filter.mpr ⟨mem_Icc.mpr (by decide), prime_two, by decide, ?_⟩
  rw [show (256 : ℕ) = 2 ^ 8 by decide, Nat.cast_pow, Real.log_pow]
  norm_num
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end Nat.SquareInterval
