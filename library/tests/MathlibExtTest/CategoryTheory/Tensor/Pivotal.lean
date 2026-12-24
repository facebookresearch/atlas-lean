/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Tensor.Pivotal

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.ExactPairing MetaMathlibExt

section Rigid

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

-- The pivotal structure at the unit is the inverse of the canonical comparison.
example (j : PivotalStructure C) :
    j.iso.hom.app (𝟙_ C) = (rightDoubleDualUnitIso C).inv := by
  rw [← cancel_mono (rightDoubleDualUnitIso C).hom, Iso.inv_hom_id]
  exact j.unit

-- Left and right dimensions use opposite orders of the chosen dual and its double dual.
example (j : PivotalStructure C) (X : C) :
    j.leftTrace (𝟙 X) = η_ X (Xᘁ) ≫ ((j.iso.app X).hom ⊗ₘ 𝟙 (Xᘁ)) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ) := by
  simp only [PivotalStructure.leftTrace, Category.id_comp]

example (j : PivotalStructure C) (X : C) :
    j.rightTrace (𝟙 X) = η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (𝟙 (Xᘁ) ⊗ₘ (j.iso.app X).inv) ≫ ε_ X (Xᘁ) := by
  erw [PivotalStructure.rightTrace, Category.comp_id]

end Rigid

section Fusion

variable {k C : Type*} [Field k] [Category* C] [Fusion k C] [IsAlgClosed k]

-- The identification sends each scalar to that scalar times the identity, not just to an
-- arbitrary isomorphic copy of the field.
example (c : k) : (Fusion.unitEndAlgEquiv k C c).asHom = c • 𝟙 (𝟙_ C) := by
  change (algebraMap k (End (𝟙_ C)) c).asHom = _
  rw [Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.one_asHom]

end Fusion
