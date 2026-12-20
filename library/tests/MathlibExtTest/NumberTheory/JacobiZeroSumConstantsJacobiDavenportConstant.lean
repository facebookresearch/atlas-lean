/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiDavenportConstant
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum

/-!
# Tests for Jacobi-symbol-one Davenport constants

The forcing properties are applied to three-term sequences modulo seven and seventy-seven.
The leastness property also rules out a forcing length of two for each modulus.
Modulo 1001, four terms force a weighted zero-sum subsequence, while some three-term
sequence has none.
-/

public section

open MetaMathlibExt
open scoped ArithmeticFunction.Omega

namespace MathlibExtTest.NumberTheory.JacobiZeroSumConstantsJacobiDavenportConstant

private theorem least_seven :
    IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod 7,
      HasWeightedZeroSumSubseq (jacobiOneSet 7) x} 3 :=
  (jacobi_davenport_constant 7 (by decide)
    (by exact (by decide : Nat.Prime 7).squarefree)).1 (by decide)

private theorem least_seventy_seven :
    IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod 77,
      HasWeightedZeroSumSubseq (jacobiOneSet 77) x} 3 := by
  have hΩ : Ω 77 = 2 := by
    change Ω (7 * 11) = 2
    rw [ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 7),
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 11)]
  have hsf : Squarefree 77 := by
    change Squarefree (7 * 11)
    exact Nat.squarefree_mul_iff.mpr ⟨by decide,
      (by decide : Nat.Prime 7).squarefree, (by decide : Nat.Prime 11).squarefree⟩
  have h7 : ∀ p ∈ (77 : ℕ).primeFactors, 7 ≤ p := by
    change ∀ p ∈ (7 * 11 : ℕ).primeFactors, 7 ≤ p
    rw [Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by decide : Nat.Prime 7),
      Nat.Prime.primeFactors (by decide : Nat.Prime 11)]
    decide
  have h := (jacobi_davenport_constant 77 (by decide) hsf).2 (by decide) h7
  simpa only [hΩ, Nat.reduceAdd, HasWeightedZeroSumSubseq] using h

private theorem least_one_thousand_one :
    IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod 1001,
      HasWeightedZeroSumSubseq (jacobiOneSet 1001) x} 4 := by
  have hΩ : Ω 1001 = 3 := by
    change Ω (7 * 11 * 13) = 3
    rw [ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 7),
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 11),
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 13)]
  have hsf : Squarefree 1001 := by
    change Squarefree (7 * 11 * 13)
    exact Nat.squarefree_mul_iff.mpr ⟨by decide,
      Nat.squarefree_mul_iff.mpr ⟨by decide,
        (by decide : Nat.Prime 7).squarefree, (by decide : Nat.Prime 11).squarefree⟩,
      (by decide : Nat.Prime 13).squarefree⟩
  have h7 : ∀ p ∈ (1001 : ℕ).primeFactors, 7 ≤ p := by
    change ∀ p ∈ (7 * 11 * 13 : ℕ).primeFactors, 7 ≤ p
    rw [Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by decide : Nat.Prime 7),
      Nat.Prime.primeFactors (by decide : Nat.Prime 11),
      Nat.Prime.primeFactors (by decide : Nat.Prime 13)]
    decide
  have hnp : ¬ Nat.Prime 1001 := by
    change ¬ Nat.Prime (7 * 11 * 13)
    exact Nat.not_prime_mul (by decide) (by decide)
  have h := (jacobi_davenport_constant 1001 (by decide) hsf).2 hnp h7
  simpa only [hΩ, Nat.reduceAdd, HasWeightedZeroSumSubseq] using h

example (x : Fin 3 → ZMod 7) : HasWeightedZeroSumSubseq (jacobiOneSet 7) x :=
  least_seven.1.2 x

example : ∃ x : Fin 2 → ZMod 7, ¬ HasWeightedZeroSumSubseq (jacobiOneSet 7) x := by
  by_contra h
  push Not at h
  have hle := least_seven.2 ⟨by decide, h⟩
  omega

example (x : Fin 3 → ZMod 77) : HasWeightedZeroSumSubseq (jacobiOneSet 77) x :=
  least_seventy_seven.1.2 x

example : ∃ x : Fin 2 → ZMod 77, ¬ HasWeightedZeroSumSubseq (jacobiOneSet 77) x := by
  by_contra h
  push Not at h
  have hle := least_seventy_seven.2 ⟨by decide, h⟩
  omega

example (x : Fin 4 → ZMod 1001) : HasWeightedZeroSumSubseq (jacobiOneSet 1001) x :=
  least_one_thousand_one.1.2 x

example : ∃ x : Fin 3 → ZMod 1001, ¬ HasWeightedZeroSumSubseq (jacobiOneSet 1001) x := by
  by_contra h
  push Not at h
  have hle := least_one_thousand_one.2 ⟨by decide, h⟩
  omega

end MathlibExtTest.NumberTheory.JacobiZeroSumConstantsJacobiDavenportConstant
