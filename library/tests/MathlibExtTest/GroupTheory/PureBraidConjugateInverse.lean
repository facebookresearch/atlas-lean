/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PureBraidConjugateInverse
import Mathlib.GroupTheory.Perm.Cycle.Concrete

open CoxeterMatrix.ArtinGroup
open MathlibExt.GroupTheory.PureBraidConjugateInverseKourovka11Problem54Wanted

-- The two generators of the braid group on three strands.
local notation "a" => of (CoxeterMatrix.A 2) 0
local notation "b" => of (CoxeterMatrix.A 2) 1

private theorem braid : a * b * a = b * a * b := by
  simpa [mul_assoc, show (CoxeterMatrix.A 2) 0 1 = 3 from rfl] using
    braid_relation (CoxeterMatrix.A 2) (i := 0) (j := 1) (by decide) (by decide)

private theorem mem_pure : a ^ 2 * (b ^ 2)⁻¹ ∈ pureBraidGroup 2 :=
  mul_mem (Subgroup.subset_normalClosure ⟨0, rfl⟩)
    (inv_mem (Subgroup.subset_normalClosure ⟨1, rfl⟩))

-- The half twist `a * b * a` exchanges the generators.
private theorem halfTwist_conj :
    a * b * a * (a ^ 2 * (b ^ 2)⁻¹) * (a * b * a)⁻¹ = (a ^ 2 * (b ^ 2)⁻¹)⁻¹ := by
  have hab : SemiconjBy (a * b * a) a b :=
    (congrArg (· * a) braid).trans (by simp only [mul_assoc])
  have hba : SemiconjBy (a * b * a) b a :=
    (mul_assoc a b a ▸ mul_assoc a (b * a) b).trans (by rw [braid])
  rw [mul_inv_eq_iff_eq_mul, mul_inv_rev, inv_inv]
  exact (hab.pow_right 2).mul_right (hba.pow_right 2).inv_right

-- The squares of the generators differ, because two permutations of four letters that satisfy the
-- braid relation have different squares.
private theorem sq_ne_sq : a ^ 2 ≠ b ^ 2 := by
  let f : Fin 2 → Equiv.Perm (Fin 4) := ![c[1, 2, 3], c[0, 1, 3]]
  have hf : ∀ r ∈ (CoxeterMatrix.A 2).artinRelationsSet, FreeGroup.lift f r = 1 := by
    rintro _ ⟨i, j, hij, -, rfl⟩
    rw [CoxeterMatrix.artinRelation, map_mul, map_inv, mul_inv_eq_one,
      CoxeterMatrix.map_alternatingWord, CoxeterMatrix.map_alternatingWord,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    revert i j
    decide
  intro h
  have hsq : f 0 ^ 2 = f 1 ^ 2 := congrArg (PresentedGroup.toGroup hf) h
  revert hsq
  decide

-- The conjugating braid has to be pure: the half twist inverts a nontrivial pure braid.
example : ∃ β ∈ pureBraidGroup 2, β ≠ 1 ∧ ∃ γ, γ * β * γ⁻¹ = β⁻¹ :=
  ⟨_, mem_pure, fun h => sq_ne_sq (mul_inv_eq_one.mp h), _, halfTwist_conj⟩

-- Hence the half twist on three strands is not pure.
example : a * b * a ∉ pureBraidGroup 2 := fun h =>
  sq_ne_sq (mul_inv_eq_one.mp (pureBraidConjInvTrivial_holds 2 _ mem_pure ⟨_, h, halfTwist_conj⟩))
