/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.NilpotentCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.NormNum

open Module LinearMap

namespace NilpotentCountTest

-- The empty matrix is nilpotent; in dimension one only the zero scalar is nilpotent.
example (K : Type*) [Field K] [Finite K] :
    Nat.card {A : Matrix (Fin 0) (Fin 0) K // IsNilpotent A} = 1 ∧
    Nat.card {A : Matrix (Fin 1) (Fin 1) K // IsNilpotent A} = 1 := by
  simp [Matrix.natCard_isNilpotent]

-- Test on a vector space not presented as a matrix space.
example : Nat.card {T : End (ZMod 3) (ZMod 3 × ZMod 3) // IsNilpotent T} = 9 := by
  rw [Module.End.natCard_isNilpotent, Module.finrank_prod]
  norm_num [Module.finrank_self, Nat.card_eq_fintype_card, ZMod.card]

-- The result uses the order, not the characteristic, of the field.
example : Nat.card {A : Matrix (Fin 3) (Fin 3) (GaloisField 2 2) // IsNilpotent A} = 4096 := by
  rw [Matrix.natCard_isNilpotent, GaloisField.card 2 2 (by decide : (2 : ℕ) ≠ 0)]
  decide

private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) (ZMod 2)

-- Independently test all sixteen binary matrices: in dimension two nilpotence is square-zero.
private lemma nilpotent_iff_sq_eq_zero (A : Mat₂) : IsNilpotent A ↔ A ^ 2 = 0 := by
  refine ⟨?_, fun h => ⟨2, h⟩⟩
  rintro ⟨k, hk⟩
  let e := Matrix.toLinAlgEquiv' (n := Fin 2) (R := ZMod 2)
  have hpow : (e A) ^ k = 0 := by rw [← map_pow, hk, map_zero]
  have hle := Module.End.ker_pow_le_ker_pow_finrank (e A) k
  have hz : (e A) ^ 2 = 0 := by
    apply LinearMap.ext
    intro v
    have hv : v ∈ ker ((e A) ^ k) := by simp [hpow]
    change ((e A) ^ 2) v = 0
    simpa only [finrank_fin_fun] using LinearMap.mem_ker.mp (hle hv)
  apply e.injective
  rw [map_pow, hz, map_zero]

example : Nat.card {A : Mat₂ // IsNilpotent A} = 4 := by
  let f := Equiv.subtypeEquivRight nilpotent_iff_sq_eq_zero
  rw [Nat.card_congr f, Nat.card_eq_fintype_card]
  decide +kernel

end NilpotentCountTest

namespace NilpotentCountTest

-- Check both numerators directly, over all 256 ordered pairs of binary two-by-two matrices.
private theorem pairCounts :
    Nat.card {p : Mat₂ × Mat₂ // p.1 * p.2 = 0 ∧ p.2 * p.1 = 0} = 40 ∧
    Nat.card {p : Mat₂ × Mat₂ // p.1 * p.2 = 0 ∧ p.2 * p.1 = 0 ∧
      IsNilpotent p.1 ∧ IsNilpotent p.2} = 10 := by
  let e := Equiv.subtypeEquivRight (fun p : Mat₂ × Mat₂ =>
    and_congr_right fun (_ : p.1 * p.2 = 0) => and_congr_right fun (_ : p.2 * p.1 = 0) =>
      and_congr (nilpotent_iff_sq_eq_zero p.1) (nilpotent_iff_sq_eq_zero p.2))
  constructor
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide +kernel

example : Matrix.nilpotentAnnihilatingPairMass (ZMod 2) 2 = 5 / 3 ∧
    Matrix.annihilatingPairMass (ZMod 2) 2 = 20 / 3 := by
  have hg : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) = 6 := by
    rw [Matrix.card_GL_field, ZMod.card]; decide
  constructor
  · rw [Matrix.nilpotentAnnihilatingPairMass, pairCounts.2, hg]; norm_num
  · rw [Matrix.annihilatingPairMass, pairCounts.1, hg]; norm_num

-- Check the weights 3, 2, 1 without counting the same dimension twice.
example : let u := Matrix.nilpotentAnnihilatingPairMass (ZMod 2)
    Matrix.annihilatingPairMass (ZMod 2) 2 = 3 + 2 * u 1 + u 2 := by
  have hu := (Matrix.nilpotentAnnihilatingPairMass_secondDifference (ZMod 2)).2.1
  have h := Matrix.annihilatingPairMass_eq_sum (ZMod 2) 2
  norm_num [Finset.sum_range_succ, hu] at h
  exact h

example : let t := Matrix.annihilatingPairMass (ZMod 2)
    Matrix.nilpotentAnnihilatingPairMass (ZMod 2) 2 = t 2 - 2 * t 1 + 1 := by
  obtain ⟨ht, _, _, h⟩ := Matrix.nilpotentAnnihilatingPairMass_secondDifference (ZMod 2)
  simpa only [ht] using h 0

end NilpotentCountTest
