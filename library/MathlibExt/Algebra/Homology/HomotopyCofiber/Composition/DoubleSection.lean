/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.DoubleProjection

/-!
# A section of the double-cofiber projection

The target inclusion into the cofiber of α ≫ β and then into the double
cofiber is nullhomotopic after precomposing by β. This follows by
precomposing the nullhomotopy of the first cofiber map with the original
inclusion of B. The cofiber universal property therefore gives a section
from the cofiber of β. Its two coordinates retain the intermediate
B term and the final E term.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberComposition

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {A B E : ChainComplex C ℤ} (α : A ⟶ B) (β : B ⟶ E)

/-- The final target embeds through the two actual right inclusions. -/
def targetInclusion : E ⟶ homotopyCofiber (first α β) :=
  homotopyCofiber.inr (α ≫ β) ≫ homotopyCofiber.inr (first α β)

/-- Precomposing the target inclusion by β gives the pulled-back first-map nullhomotopy. -/
def targetInclusionNullHomotopy : Homotopy (β ≫ targetInclusion α β) 0 :=
  (Homotopy.ofEq (by
    unfold targetInclusion
    rw [← Category.assoc, ← inr_first, Category.assoc])).trans
      (((homotopyCofiber.inrCompHomotopy (first α β)
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)).compLeft
          (homotopyCofiber.inr α)).trans (Homotopy.ofEq (by simp)))

/-- The actual nullhomotopy produces the section by the cofiber universal property. -/
def sectionMap : homotopyCofiber β ⟶ homotopyCofiber (first α β) :=
  homotopyCofiber.desc β (targetInclusion α β) (targetInclusionNullHomotopy α β)

/-- The section retains the final target inclusion. -/
@[reassoc] theorem inr_sectionMap :
    homotopyCofiber.inr β ≫ sectionMap α β = targetInclusion α β :=
  homotopyCofiber.inr_desc _ _ _

/-- The adjacent nullhomotopy component is the intermediate target inclusion. -/
theorem targetInclusionNullHomotopy_hom (i j : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    (targetInclusionNullHomotopy α β).hom i j =
      homotopyCofiber.inrX α i ≫ homotopyCofiber.inlX (first α β) i j hji := by
  simp [targetInclusionNullHomotopy, homotopyCofiber.inrCompHomotopy_hom]

/-- The section sends the shifted B coordinate to the outer shifted B coordinate. -/
@[reassoc] theorem inlX_sectionMap (i j : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inlX β i j hji ≫ (sectionMap α β).f j =
      homotopyCofiber.inrX α i ≫ homotopyCofiber.inlX (first α β) i j hji := by
  rw [homotopyCofiber.inlX_desc_f, targetInclusionNullHomotopy_hom]

/-- The section sends the E coordinate through the two right inclusions. -/
@[reassoc] theorem inrX_sectionMap (i : ℤ) :
    homotopyCofiber.inrX β i ≫ (sectionMap α β).f i =
      homotopyCofiber.inrX (α ≫ β) i ≫ homotopyCofiber.inrX (first α β) i := by
  rw [homotopyCofiber.inrX_desc_f]
  rfl

/-- The section is a right inverse of the double-cofiber projection. -/
theorem sectionMap_projection : sectionMap α β ≫ projection α β = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro i
  have hp : (ComplexShape.down ℤ).Rel i (i - 1) := by
    simp [ComplexShape.down_Rel]
  apply homotopyCofiber.ext_from_X β (i - 1) i hp
  · rw [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      ← Category.assoc, inlX_sectionMap, Category.assoc,
      inrX_inlX_projection, Category.comp_id]
  · rw [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      ← Category.assoc, inrX_sectionMap, Category.assoc,
      inrX_inrX_projection, Category.comp_id]

/-- The section is monic because its actual projection is a right inverse. -/
instance sectionMap_mono : Mono (sectionMap α β) :=
  mono_of_mono_fac (sectionMap_projection α β)

/-- The projection is epic because it has the computed section. -/
instance projection_epi : Epi (projection α β) :=
  epi_of_epi_fac (sectionMap_projection α β)

end HomologicalComplex.CofiberComposition
