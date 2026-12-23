/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularInverseProductMeanModularProductSumTwoMeanSquare

/-!
# Tests for the mean square of the error in the modular product sum of two factors

Both sides of `MetaMathlibExt.modularProductSum_two_mean_square` at the modulus 3, and its bound at
the exponent `5 + 1/2` for a prime, a prime square and a modulus with two prime factors.
-/

namespace MathlibExtTest.NumberTheory.ModularInverseProductMeanModularProductSumTwoMeanSquare

open Finset MetaMathlibExt

/-- Modulo 3 the errors are `5 - 9/2` and `4 - 9/2`, so their squares add up to `1/2`. -/
example : ∑ m ∈ Icc 1 3 with Nat.Coprime m 3,
    ((modularProductSum 2 3 m : ℝ) - (3 : ℝ) ^ 2 * Nat.totient 3 / 4) ^ 2 = 1 / 2 := by
  rw [show (Icc 1 3).filter (Nat.Coprime · 3) = {1, 2} by decide, sum_pair (by decide),
    show modularProductSum 2 3 1 = 5 by decide, show modularProductSum 2 3 2 = 4 by decide,
    show Nat.totient 3 = 2 by decide]
  norm_num

/-- Modulo 3 the main term is `21/2`. -/
example : 5 * xuZhangConstant 3 / 144 * ((3 : ℝ) * Nat.totient 3) ^ 3 = 21 / 2 := by
  rw [xuZhangConstant, Nat.prime_three.primeFactors, prod_singleton,
    Nat.prime_three.factorization_self, show Nat.totient 3 = 2 by decide]
  norm_num

/-- One constant controls the error at the moduli 3, 9 and 15. -/
example : ∃ C : ℝ, ∀ n ∈ ({3, 9, 15} : Finset ℕ),
    |(∑ m ∈ Icc 1 n with Nat.Coprime m n,
          ((modularProductSum 2 n m : ℝ) - (n : ℝ) ^ 2 * n.totient / 4) ^ 2) -
        5 * xuZhangConstant n / 144 * ((n : ℝ) * n.totient) ^ 3| ≤
      C * (n : ℝ) ^ (5 + (1 / 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := modularProductSum_two_mean_square (ε := 1 / 2) (by norm_num)
  refine ⟨C, fun n hn => ?_⟩
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact hC 3 le_rfl (by decide)
  · exact hC 9 (by norm_num) (by decide)
  · exact hC 15 (by norm_num) (by decide)

end MathlibExtTest.NumberTheory.ModularInverseProductMeanModularProductSumTwoMeanSquare
