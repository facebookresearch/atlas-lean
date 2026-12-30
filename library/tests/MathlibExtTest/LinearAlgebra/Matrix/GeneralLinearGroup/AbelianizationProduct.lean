/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.AbelianizationProduct

/-! Ordinary-import checks of the product equivalence and its coordinate maps. -/

open Matrix Matrix.GeneralLinearGroup

section

variable {n R S : Type*} [Fintype n] [DecidableEq n] [Semiring R] [Semiring S]

example (A : GL n (R × S)) :
    abelianizationProdSemiringEquiv (Group.Abelianization.of A) =
      (Group.Abelianization.of (mapRingHom (RingHom.fst R S) A),
        Group.Abelianization.of (mapRingHom (RingHom.snd R S) A)) :=
  Prod.ext (abelianizationProdSemiringEquiv_of_fst A) (abelianizationProdSemiringEquiv_of_snd A)

example (A : GL n (R × S)) :
    abelianizationProdSemiringEquiv (Group.Abelianization.of A) =
      (Group.Abelianization.of ((prodSemiringEquiv n A).1),
        Group.Abelianization.of ((prodSemiringEquiv n A).2)) := by
  apply Prod.ext
  · rw [abelianizationProdSemiringEquiv_of_fst, prodSemiringEquiv_apply_fst]
  · rw [abelianizationProdSemiringEquiv_of_snd, prodSemiringEquiv_apply_snd]

end

private def negUnit : ℤˣ := ⟨-1, -1, by decide, by decide⟩

private def leftScalar : GL (Fin 1) ℤ := scalar (Fin 1) negUnit

private def rankOneWitness : GL (Fin 1) (ℤ × ℤ) :=
  (prodSemiringEquiv (Fin 1)).symm (leftScalar, 1)

example : (rankOneWitness : Matrix (Fin 1) (Fin 1) (ℤ × ℤ)) 0 0 = (-1, 1) := by
  rw [rankOneWitness, coe_prodSemiringEquiv_symm_apply]
  decide

example :
    (abelianizationProdSemiringEquiv (Group.Abelianization.of rankOneWitness)).1 ≠ 1 ∧
      (abelianizationProdSemiringEquiv (Group.Abelianization.of rankOneWitness)).2 = 1 := by
  have hpair : prodSemiringEquiv (Fin 1) rankOneWitness = (leftScalar, 1) :=
    (prodSemiringEquiv (Fin 1)).apply_symm_apply _
  rw [abelianizationProdSemiringEquiv_of_fst, abelianizationProdSemiringEquiv_of_snd,
    ← prodSemiringEquiv_apply_fst, ← prodSemiringEquiv_apply_snd, hpair]
  refine ⟨?_, map_one _⟩
  intro h
  have hd := congrArg (Group.Abelianization.lift (det : GL (Fin 1) ℤ →* ℤˣ)) h
  rw [Group.Abelianization.lift_apply_of, map_one, leftScalar, det_scalar,
    Fintype.card_fin, pow_one] at hd
  exact (by decide : negUnit ≠ 1) hd
