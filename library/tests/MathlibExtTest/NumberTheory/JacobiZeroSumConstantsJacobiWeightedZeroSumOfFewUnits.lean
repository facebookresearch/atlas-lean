/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiWeightedZeroSumOfFewUnits

/-!
# Tests for Jacobi-weighted zero sums with few unit terms

The sequences `(3, 3, 5, 5)` and `(1, 3, 5)` modulo fifteen have zero and one unit terms,
respectively. Each has two terms coprime to each prime factor and a nonzero unweighted sum.
Both tests apply the theorem of Santanu Mondal, Krishnendu Paul and Shameek Paul,
*Zero-Sum Constants Related to the Jacobi Symbol*, Journal of Integer Sequences 27 (2024),
Article 24.1.7 (arXiv:2111.14477), Lemma 21.
-/

namespace MathlibExtTest.NumberTheory.JacobiZeroSumConstantsJacobiWeightedZeroSumOfFewUnits

open MetaMathlibExt

open Classical in
private theorem no_unit_terms :
    ∃ a : Fin 4 → ZMod 15, (∀ i, a i ∈ jacobiOneSet 15) ∧
      ∑ i, a i * ![3, 3, 5, 5] i = 0 := by
  let x : Fin 4 → ZMod 15 := ![3, 3, 5, 5]
  have hunit : ∀ i : Fin 4, ¬ IsUnit (x i) := by
    intro i
    fin_cases i <;> first
      | exact fun h => (by decide : ¬ Nat.Coprime 3 15) ((ZMod.isUnit_iff_coprime 3 15).mp h)
      | exact fun h => (by decide : ¬ Nat.Coprime 5 15) ((ZMod.isUnit_iff_coprime 5 15).mp h)
  exact jacobi_weighted_zero_sum_of_few_units 15 4 (by decide) (by
    rw [(by decide : 15 = 3 * 5), Nat.squarefree_mul (by decide)]
    exact ⟨(by decide : Nat.Prime 3).squarefree, (by decide : Nat.Prime 5).squarefree⟩)
    x (by
      have hpf : (15 : ℕ).primeFactors = {3, 5} := by
        rw [(by decide : 15 = 3 * 5), Nat.primeFactors_mul (by decide) (by decide),
          Nat.Prime.primeFactors (by decide : Nat.Prime 3),
          Nat.Prime.primeFactors (by decide : Nat.Prime 5)]
        decide
      rw [hpf]
      decide) (by simp [hunit])

open Classical in
private theorem one_unit_term :
    ∃ a : Fin 3 → ZMod 15, (∀ i, a i ∈ jacobiOneSet 15) ∧
      ∑ i, a i * ![1, 3, 5] i = 0 := by
  let x : Fin 3 → ZMod 15 := ![1, 3, 5]
  have hunit : ∀ i : Fin 3, IsUnit (x i) ↔ i = 0 := by
    intro i
    fin_cases i
    · change IsUnit (1 : ZMod 15) ↔ (0 : Fin 3) = 0
      simp
    · exact (ZMod.isUnit_iff_coprime 3 15).trans (by decide)
    · exact (ZMod.isUnit_iff_coprime 5 15).trans (by decide)
  exact jacobi_weighted_zero_sum_of_few_units 15 3 (by decide) (by
    rw [(by decide : 15 = 3 * 5), Nat.squarefree_mul (by decide)]
    exact ⟨(by decide : Nat.Prime 3).squarefree, (by decide : Nat.Prime 5).squarefree⟩)
    x (by
      have hpf : (15 : ℕ).primeFactors = {3, 5} := by
        rw [(by decide : 15 = 3 * 5), Nat.primeFactors_mul (by decide) (by decide),
          Nat.Prime.primeFactors (by decide : Nat.Prime 3),
          Nat.Prime.primeFactors (by decide : Nat.Prime 5)]
        decide
      rw [hpf]
      decide) (by simp [hunit, Finset.filter_eq'])

example : (∑ i : Fin 4, (![3, 3, 5, 5] i : ZMod 15)) ≠ 0 := by decide

example : (∑ i : Fin 3, (![1, 3, 5] i : ZMod 15)) ≠ 0 := by decide

end MathlibExtTest.NumberTheory.JacobiZeroSumConstantsJacobiWeightedZeroSumOfFewUnits
