/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.ChiralWord

/-!
# Elements which no automorphism inverts: the role of the rank
-/

open FreeGroup

-- The element is not a free generator.
example : ∃ w : FreeGroup (Fin 2), (∀ h : MulAut (FreeGroup (Fin 2)), h w ≠ w⁻¹) ∧
    ∀ i, w ≠ of i := by
  obtain ⟨w, -, -, hw⟩ := exists_chiral_isFilling (α := Fin 2)
  refine ⟨w, hw, ?_⟩
  rintro i rfl
  obtain ⟨σ, hσ⟩ := exists_mulAut_inv i
  exact hw σ hσ

-- In rank one some automorphism inverts every element.
example : ∃ σ : MulAut (FreeGroup Unit), ∀ x, σ x = x⁻¹ := by
  obtain ⟨σ, hσ⟩ := exists_mulAut_inv ()
  refine ⟨σ, fun x => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, x = of () ^ n :=
    ⟨_, (freeGroupUnitEquivInt.symm_apply_apply x).symm⟩
  rw [map_zpow, hσ, inv_zpow]
