/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TriangularRepresentationCompositions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests of the triangular composition formula -/

open MetaMathlibExt

-- The empty composition contributes one, even when the exponent is zero.
example (k : ℤ) : (sumOfTriangularRepCount k 0 : ℚ) = 1 := by
  rw [sumOfTriangularRepCount_eq_sum_compositions]
  simp [Composition.length, (Composition.blocks_eq_nil _).mpr rfl, composition_card]

-- At degree two the two ordered compositions give -k/2 and k²/2 respectively.
private lemma degree_two (k : ℤ) :
    (sumOfTriangularRepCount k 2 : ℚ) = (k : ℚ) * (k - 1) / 2 := by
  let a : Composition 2 := ⟨[2], by simp, rfl⟩
  let b : Composition 2 := ⟨[1, 1], by simp, rfl⟩
  have hab : a ≠ b := fun h ↦ by cases congrArg Composition.blocks h
  have he : (Finset.univ : Finset (Composition 2)) = {a, b} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [composition_card, hab]
  have h1 : triangularLogCoeff 1 = 1 := by rw [triangularLogCoeff]; with_unfolding_all decide
  have h2 : triangularLogCoeff 2 = -1 / 2 := by rw [triangularLogCoeff]; with_unfolding_all decide
  rw [sumOfTriangularRepCount_eq_sum_compositions, he, Finset.sum_pair hab]
  norm_num [a, b, Composition.length, h1, h2, Nat.factorial]
  ring

example : (sumOfTriangularRepCount 1 2 : ℚ) = 0 := by norm_num [degree_two]
example : (sumOfTriangularRepCount 0 2 : ℚ) = 0 := by norm_num [degree_two]
example : (sumOfTriangularRepCount (-1) 2 : ℚ) = 1 := by norm_num [degree_two]

-- The divisors of 2 give d_F(2) = 1 - 2 = -1, so b_2 = -1/2.
example : triangularLogCoeff 2 * ((2 : ℕ) : ℚ) = -1 := by
  have h : (∑ d ∈ Nat.divisors 2, (-1 : ℤ) ^ (d - 1) * (d : ℤ)) = -1 := by decide
  rw [triangularLogCoeff_mul, h]
  norm_num

-- 3 = 2 · 3 / 2 is the triangular number of index 2, and the coefficient of q^3 is 1.
example : (Set.ncard {k : ℕ | k * (k + 1) / 2 = 3} : ℤ) = 1 :=
  (coeff_triangularThetaSeries_ncard 3).symm.trans coeff_triangularThetaSeries_small.2.2.2
