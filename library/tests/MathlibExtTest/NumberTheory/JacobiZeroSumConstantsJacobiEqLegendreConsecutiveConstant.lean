/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreConsecutiveConstant
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum

/-!
# Tests for the Jacobi–Legendre consecutive constant

The examples check minimal forcing lengths over a prime field and over a product
of three distinct primes.
-/

open scoped ArithmeticFunction.Omega

namespace MathlibExtTest.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreConsecutiveConstant

open MetaMathlibExt

example : weightedConsecutiveConstant 7 (jacobiEqSet 7 7) = 2 := by
  have hp : Nat.Prime 7 := by decide
  have hs : Nat.primeFactors 7 = {7} := hp.primeFactors
  have h7 : ∀ p ∈ Nat.primeFactors 7, 7 ≤ p := by simp [hs]
  have hm : 7 ∈ Nat.primeFactors 7 := by simp [hs]
  have hΩ : Ω 7 = 1 := ArithmeticFunction.cardFactors_apply_prime hp
  apply (weightedConsecutiveConstant_eq_iff_isLeast (by decide)).mpr
  simpa only [weightedConsecutiveDefiningSet, hasConsecutiveWeightedZeroSumSubseq_iff, hΩ,
    pow_one] using jacobi_eq_legendre_consecutive_constant 7 7 hp.squarefree h7
      (by rw [hΩ]; decide) hm

private theorem composite_constant :
    weightedConsecutiveConstant 1001 (jacobiEqSet 1001 11) = 8 := by
  have hp : Nat.Prime 7 := by decide
  have hq : Nat.Prime 11 := by decide
  have hr : Nat.Prime 13 := by decide
  have hsf : Squarefree 1001 := by
    change Squarefree ((7 * 11) * 13)
    exact (Nat.squarefree_mul (by decide : Nat.Coprime (7 * 11) 13)).mpr
      ⟨(Nat.squarefree_mul (by decide : Nat.Coprime 7 11)).mpr
        ⟨hp.squarefree, hq.squarefree⟩, hr.squarefree⟩
  have hs : Nat.primeFactors 1001 = ({7} ∪ {11}) ∪ {13} := by
    change Nat.primeFactors ((7 * 11) * 13) = _
    rw [Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide), hp.primeFactors, hq.primeFactors,
      hr.primeFactors]
  have h7 : ∀ p ∈ Nat.primeFactors 1001, 7 ≤ p := by
    intro p hp
    rw [hs] at hp
    simp only [Finset.mem_union, Finset.mem_singleton] at hp
    rcases hp with (rfl | rfl) | rfl <;> decide
  have hm : 11 ∈ Nat.primeFactors 1001 := by simp [hs]
  have hΩ : Ω 1001 = 3 := by
    change Ω ((7 * 11) * 13) = 3
    rw [ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq,
      ArithmeticFunction.cardFactors_apply_prime hr]
  apply (weightedConsecutiveConstant_eq_iff_isLeast (by decide)).mpr
  have hpow : (2 : ℕ) ^ 3 = 8 := rfl
  simpa only [weightedConsecutiveDefiningSet, hasConsecutiveWeightedZeroSumSubseq_iff, hΩ,
    hpow] using
      jacobi_eq_legendre_consecutive_constant 1001 11 hsf h7 (by rw [hΩ]; decide) hm

example (x : Fin 8 → ZMod 1001) : HasConsecutiveWeightedZeroSumSubseq (jacobiEqSet 1001 11) x :=
  ((weightedConsecutiveConstant_eq_iff_isLeast (by decide)).mp composite_constant).1.2 x

example :
    ∃ x : Fin 7 → ZMod 1001, ¬HasConsecutiveWeightedZeroSumSubseq (jacobiEqSet 1001 11) x := by
  by_contra! h
  have hmin := (weightedConsecutiveConstant_eq_iff_isLeast (by decide)).mp composite_constant
  exact (by decide : ¬8 ≤ 7) (hmin.2 ⟨by decide, h⟩)

end MathlibExtTest.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreConsecutiveConstant
