/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Original trivialization pastings and their weak coherence

The input is an actual two-isomorphism from each displayed one-cell to
identity. Composition uses the original right unitor. Swapping the order
is proved by the actual interchange law; association uses the original
bicategory associator. No composite or unit equation is an input field.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.IdentityLoop.UnitNormalization

open CategoryTheory Category Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a : B}
  {f g h : a ⟶ a}

/-- Trivialize the original composite through its original right unitor. -/
def compositeTrivialization (L : f ≅ 𝟙 a) (M : g ≅ 𝟙 a) : f ≫ g ≅ 𝟙 a :=
  whiskerLeftIso f M ≪≫ (ρ_ f) ≪≫ L

/-- Whole original two-cell readback, without replacing either trivialization. -/
theorem compositeTrivialization_hom (L : f ≅ 𝟙 a) (M : g ≅ 𝟙 a) :
    (compositeTrivialization L M).hom =
      f ◁ M.hom ≫ (ρ_ f).hom ≫ L.hom := rfl

/-- Interchange gives the other original-unit spelling of the same composite. -/
theorem compositeTrivialization_swapped (L : f ≅ 𝟙 a) (M : g ≅ 𝟙 a) :
    compositeTrivialization L M =
      whiskerRightIso L g ≪≫ (λ_ g) ≪≫ M := by
  apply Iso.ext
  calc
    (compositeTrivialization L M).hom =
        (f ◁ M.hom ≫ L.hom ▷ (𝟙 a)) ≫ (λ_ (𝟙 a)).hom := by
      change f ◁ M.hom ≫ (ρ_ f).hom ≫ L.hom =
        (f ◁ M.hom ≫ L.hom ▷ (𝟙 a)) ≫ (λ_ (𝟙 a)).hom
      simpa only [Category.assoc, Bicategory.unitors_equal] using
        congrArg (fun z => f ◁ M.hom ≫ z)
          (Bicategory.rightUnitor_naturality L.hom).symm
    _ = (L.hom ▷ g ≫ (𝟙 a) ◁ M.hom) ≫ (λ_ (𝟙 a)).hom := by
      rw [← Bicategory.whisker_exchange L.hom M.hom]
    _ = (whiskerRightIso L g ≪≫ (λ_ g) ≪≫ M).hom := by
      change (L.hom ▷ g ≫ (𝟙 a) ◁ M.hom) ≫ (λ_ (𝟙 a)).hom =
        L.hom ▷ g ≫ (λ_ g).hom ≫ M.hom
      simpa only [Category.assoc] using
        congrArg (fun z => L.hom ▷ g ≫ z)
          (Bicategory.leftUnitor_naturality M.hom)

/-- Full associativity of the actual three-trivialization pasting. -/
theorem compositeTrivialization_assoc (L : f ≅ 𝟙 a) (M : g ≅ 𝟙 a)
    (N : h ≅ 𝟙 a) :
    compositeTrivialization (compositeTrivialization L M) N =
      (α_ f g h) ≪≫ compositeTrivialization L (compositeTrivialization M N) := by
  apply Iso.ext
  change (f ≫ g) ◁ N.hom ≫ (ρ_ (f ≫ g)).hom ≫
      f ◁ M.hom ≫ (ρ_ f).hom ≫ L.hom =
    (α_ f g h).hom ≫ f ◁ (g ◁ N.hom ≫ (ρ_ g).hom ≫ M.hom) ≫
      (ρ_ f).hom ≫ L.hom
  simp only [Bicategory.comp_whiskerLeft, Bicategory.rightUnitor_comp,
    Bicategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- The nested pasting exposes the original cap before its arbitrary suffix. -/
theorem compositeTrivialization_nested (L : f ≅ 𝟙 a) (M : g ≅ 𝟙 a)
    (N : h ≅ 𝟙 a) :
    compositeTrivialization L (compositeTrivialization M N) =
      (α_ f g h).symm ≪≫ whiskerRightIso (compositeTrivialization L M) h ≪≫
        (λ_ h) ≪≫ N := by
  apply Iso.ext
  apply (cancel_epi (α_ f g h).hom).mp
  calc
    (α_ f g h).hom ≫
        (compositeTrivialization L (compositeTrivialization M N)).hom =
        (compositeTrivialization (compositeTrivialization L M) N).hom :=
      (congrArg Iso.hom (compositeTrivialization_assoc L M N)).symm
    _ = (whiskerRightIso (compositeTrivialization L M) h ≪≫ (λ_ h) ≪≫ N).hom :=
      congrArg Iso.hom (compositeTrivialization_swapped (compositeTrivialization L M) N)
    _ = (α_ f g h).hom ≫
        ((α_ f g h).symm ≪≫
          whiskerRightIso (compositeTrivialization L M) h ≪≫ (λ_ h) ≪≫ N).hom := by
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

/-- Left unit trivialization with the actual bicategory left unitor. -/
theorem compositeTrivialization_left_unit (L : f ≅ 𝟙 a) :
    compositeTrivialization (Iso.refl (𝟙 a)) L = (λ_ f) ≪≫ L := by
  apply Iso.ext
  change (𝟙 a) ◁ L.hom ≫ (ρ_ (𝟙 a)).hom ≫ 𝟙 (𝟙 a) =
    (λ_ f).hom ≫ L.hom
  simpa only [Category.comp_id, Bicategory.unitors_equal] using
    (Bicategory.leftUnitor_naturality L.hom)

/-- Right unit trivialization with the actual bicategory right unitor. -/
theorem compositeTrivialization_right_unit (L : f ≅ 𝟙 a) :
    compositeTrivialization L (Iso.refl (𝟙 a)) = (ρ_ f) ≪≫ L := by
  apply Iso.ext
  change f ◁ 𝟙 (𝟙 a) ≫ (ρ_ f).hom ≫ L.hom = (ρ_ f).hom ≫ L.hom
  rw [Bicategory.whiskerLeft_id, Category.id_comp]

end CategoryTheory.Bicategory.IdentityLoop.UnitNormalization
