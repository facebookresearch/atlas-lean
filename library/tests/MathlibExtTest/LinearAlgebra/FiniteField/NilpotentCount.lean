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
