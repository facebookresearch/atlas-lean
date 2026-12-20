/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Octahedral.Associator

/-!
# The native four-map cofiber associator pentagon

Four original chain maps have five bracketed composite arrows. The two
whiskered associators are identity-endpoint arrow isomorphisms. Together
with the three-map associator, they give the two routes of the pentagon.
Functoriality of the native cofiber map makes those routes equal as chain maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberOctahedral

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {A B E K L : ChainComplex C ℤ}
variable (α : A ⟶ B) (β : B ⟶ E) (γ : E ⟶ K) (δ : K ⟶ L)

/-- The initial triple associator is whiskered by the actual fourth arrow. -/
def rightWhiskeredArrowIso :
    Arrow.mk (((α ≫ β) ≫ γ) ≫ δ) ≅ Arrow.mk ((α ≫ (β ≫ γ)) ≫ δ) :=
  Arrow.isoMk (Iso.refl A) (Iso.refl L) (by
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, Category.assoc])

/-- The final triple associator is whiskered by the actual first arrow. -/
def leftWhiskeredArrowIso :
    Arrow.mk (α ≫ ((β ≫ γ) ≫ δ)) ≅ Arrow.mk (α ≫ (β ≫ (γ ≫ δ))) :=
  Arrow.isoMk (Iso.refl A) (Iso.refl L) (by
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, Category.assoc])

/-- The initial whiskered arrow isomorphism gives its native cofiber isomorphism. -/
def rightWhiskeredIso :
    homotopyCofiber (((α ≫ β) ≫ γ) ≫ δ) ≅ homotopyCofiber ((α ≫ (β ≫ γ)) ≫ δ) :=
  homotopyCofiber.mapArrowIso (((α ≫ β) ≫ γ) ≫ δ) ((α ≫ (β ≫ γ)) ≫ δ)
    (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
    (rightWhiskeredArrowIso α β γ δ)

/-- The final whiskered arrow isomorphism gives its native cofiber isomorphism. -/
def leftWhiskeredIso :
    homotopyCofiber (α ≫ ((β ≫ γ) ≫ δ)) ≅ homotopyCofiber (α ≫ (β ≫ (γ ≫ δ))) :=
  homotopyCofiber.mapArrowIso (α ≫ ((β ≫ γ) ≫ δ)) (α ≫ (β ≫ (γ ≫ δ)))
    (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
    (leftWhiskeredArrowIso α β γ δ)

/-- Both canonical routes through the actual four-map cofiber pentagon agree. -/
theorem associator_pentagon :
    (associatorIso (α ≫ β) γ δ).hom ≫ (associatorIso α β (γ ≫ δ)).hom =
      (rightWhiskeredIso α β γ δ).hom ≫ (associatorIso α (β ≫ γ) δ).hom ≫
        (leftWhiskeredIso α β γ δ).hom := by
  unfold associatorIso rightWhiskeredIso leftWhiskeredIso homotopyCofiber.mapArrowIso
  rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp,
    ← homotopyCofiber.mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext <;>
    simp [associatorArrowIso, rightWhiskeredArrowIso, leftWhiskeredArrowIso]

/-- The initial whiskered associator preserves the original final target inclusion. -/
@[reassoc] theorem inr_rightWhiskeredIso :
    homotopyCofiber.inr (((α ≫ β) ≫ γ) ≫ δ) ≫ (rightWhiskeredIso α β γ δ).hom =
      homotopyCofiber.inr ((α ≫ (β ≫ γ)) ≫ δ) := by
  unfold rightWhiskeredIso homotopyCofiber.mapArrowIso homotopyCofiber.mapArrowHom
  rw [homotopyCofiber.inr_desc]
  simp [rightWhiskeredArrowIso]

/-- The final whiskered associator preserves that same original target inclusion. -/
@[reassoc] theorem inr_leftWhiskeredIso :
    homotopyCofiber.inr (α ≫ ((β ≫ γ) ≫ δ)) ≫ (leftWhiskeredIso α β γ δ).hom =
      homotopyCofiber.inr (α ≫ (β ≫ (γ ≫ δ))) := by
  unfold leftWhiskeredIso homotopyCofiber.mapArrowIso homotopyCofiber.mapArrowHom
  rw [homotopyCofiber.inr_desc]
  simp [leftWhiskeredArrowIso]

end HomologicalComplex.CofiberOctahedral
