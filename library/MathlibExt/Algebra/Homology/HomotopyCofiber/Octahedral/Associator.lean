/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.Basic

/-!
# The actual associator of a three-map cofiber

The two bracketings of three chain maps are equal by category associativity.
Their identity-endpoint arrow isomorphism induces the cofiber associator.
Both endpoint maps are identities, so the induced map retains the shifted
source and final target coordinates.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberOctahedral

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex.CofiberComposition

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {A B E K : ChainComplex C ℤ}
variable (α : A ⟶ B) (β : B ⟶ E) (γ : E ⟶ K)

/-- Associativity gives the identity-endpoint isomorphism of the two triple arrows. -/
def associatorArrowIso : Arrow.mk ((α ≫ β) ≫ γ) ≅ Arrow.mk (α ≫ (β ≫ γ)) :=
  Arrow.isoMk (Iso.refl A) (Iso.refl K) (by
    simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using
      (Category.assoc α β γ).symm)

/-- The two bracketings have their native cofiber isomorphism. -/
def associatorIso :
    homotopyCofiber ((α ≫ β) ≫ γ) ≅ homotopyCofiber (α ≫ (β ≫ γ)) :=
  homotopyCofiber.mapArrowIso ((α ≫ β) ≫ γ) (α ≫ (β ≫ γ))
    (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) (associatorArrowIso α β γ)

/-- The associator preserves the final target inclusion. -/
@[reassoc] theorem inr_associatorIso_hom :
    homotopyCofiber.inr ((α ≫ β) ≫ γ) ≫ (associatorIso α β γ).hom =
      homotopyCofiber.inr (α ≫ (β ≫ γ)) := by
  unfold associatorIso homotopyCofiber.mapArrowIso homotopyCofiber.mapArrowHom
  rw [homotopyCofiber.inr_desc]
  simp [associatorArrowIso]

/-- The forward associator preserves the shifted source coordinate. -/
@[reassoc] theorem inlX_associatorIso_hom (i j : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inlX ((α ≫ β) ≫ γ) i j hji ≫ (associatorIso α β γ).hom.f j =
      homotopyCofiber.inlX (α ≫ (β ≫ γ)) i j hji := by
  simp [associatorIso, homotopyCofiber.mapArrowIso,
    homotopyCofiber.mapArrowHom, homotopyCofiber.inlX_desc_f,
    homotopyCofiber.inrCompHomotopy_hom, associatorArrowIso]

/-- The forward associator preserves the final target coordinate. -/
@[reassoc] theorem inrX_associatorIso_hom (i : ℤ) :
    homotopyCofiber.inrX ((α ≫ β) ≫ γ) i ≫ (associatorIso α β γ).hom.f i =
      homotopyCofiber.inrX (α ≫ (β ≫ γ)) i := by
  simp [associatorIso, homotopyCofiber.mapArrowIso,
    homotopyCofiber.mapArrowHom, homotopyCofiber.inrX_desc_f, associatorArrowIso]

/-- The inverse associator retains the same final target inclusion. -/
@[reassoc] theorem inr_associatorIso_inv :
    homotopyCofiber.inr (α ≫ (β ≫ γ)) ≫ (associatorIso α β γ).inv =
      homotopyCofiber.inr ((α ≫ β) ≫ γ) := by
  apply (cancel_mono (associatorIso α β γ).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, inr_associatorIso_hom]

end HomologicalComplex.CofiberOctahedral
