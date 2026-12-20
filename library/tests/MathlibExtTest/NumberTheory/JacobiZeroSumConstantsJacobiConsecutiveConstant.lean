/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiConsecutiveConstant
import Mathlib.Data.Nat.Squarefree
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum

/-!
# Tests for consecutive constants with Jacobi-symbol-one weights

The prime and nonprime branches give consecutive constants three modulo seven and four
modulo seventy-seven.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Theorem 24
(`jis-2024-24.1.7-thm-24`).
-/

open scoped ArithmeticFunction.Omega

namespace MathlibExtTest.NumberTheory.JacobiZeroSumConstantsJacobiConsecutiveConstant

open MetaMathlibExt

example : weightedConsecutiveConstant 7 (jacobiOneSet 7) = 3 := by
  apply (weightedConsecutiveConstant_eq_iff_isLeast (by decide)).mpr
  simpa only [weightedConsecutiveDefiningSet, hasConsecutiveWeightedZeroSumSubseq_iff] using
    (jacobi_consecutive_constant 7 (by decide) (by decide : Nat.Prime 7).squarefree).1 (by decide)

example : weightedConsecutiveConstant 77 (jacobiOneSet 77) = 4 := by
  apply (weightedConsecutiveConstant_eq_iff_isLeast (by decide)).mpr
  have hp : Nat.Prime 7 := by decide
  have hq : Nat.Prime 11 := by decide
  have hsf : Squarefree 77 := by
    change Squarefree (7 * 11)
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 7 11)).mpr ⟨hp.squarefree, hq.squarefree⟩
  have hΩ : Ω 77 = 2 := by
    change Ω (7 * 11) = 2
    rw [ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq]
  have h7 : ∀ p ∈ Nat.primeFactors 77, 7 ≤ p := by
    change ∀ p ∈ Nat.primeFactors (7 * 11), 7 ≤ p
    rw [Nat.primeFactors_mul (by decide) (by decide), hp.primeFactors, hq.primeFactors]
    intro p hp
    simp only [Finset.mem_union, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hpow : (2 : ℕ) ^ 2 = 4 := by decide
  simpa only [weightedConsecutiveDefiningSet, hasConsecutiveWeightedZeroSumSubseq_iff, hΩ, hpow] using
    (jacobi_consecutive_constant 77 (by decide) hsf).2 (by decide) h7

end MathlibExtTest.NumberTheory.JacobiZeroSumConstantsJacobiConsecutiveConstant
