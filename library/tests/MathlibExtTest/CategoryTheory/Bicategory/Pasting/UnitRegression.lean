/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.CategoryTheory.Bicategory.Pasting.Unit

/-!
# Unit squares with chosen caps

These imported examples retain arbitrary chosen identity caps in a weak
bicategory. Mapping uses a pseudofunctor between independently universed weak
bicategories and retains both of its actual unit comparisons.
-/

namespace CategoryTheory.Bicategory.UnitRegression

open Category Pseudofunctor

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

section ChosenCaps

variable {x y z : B} (p : x ⟶ y) (q : y ⟶ z)
  {a : x ⟶ x} {b : y ⟶ y} {c : z ⟶ z}
  (eA : a ≅ 𝟙 x) (eB : b ≅ 𝟙 y) (eC : c ≅ 𝟙 z)

example : p ≫ b ≅ a ≫ p := unitNaturalityIso p eA eB

example :
    (unitNaturalityIso p eA eB).hom =
      p ◁ eB.hom ≫ (ρ_ p).hom ≫ (λ_ p).inv ≫ eA.inv ▷ p := by simp

example :
    (unitNaturalityIso p eA eB).inv =
      eA.hom ▷ p ≫ (λ_ p).hom ≫ (ρ_ p).inv ≫ p ◁ eB.inv := by simp

example :
    (twoFactorNaturalityIso (unitNaturalityIso p eA eB).symm
      (unitNaturalityIso q eB eC).symm).symm = unitNaturalityIso (p ≫ q) eA eC :=
  unitNaturalityIso_comp p q eA eB eC

-- Composition cancels the middle chosen cap in the source orientation as well.
example :
    twoFactorNaturalityIso (unitNaturalityIso p eA eB).symm
      (unitNaturalityIso q eB eC).symm = (unitNaturalityIso (p ≫ q) eA eC).symm := by
  simpa only [Iso.symm_symm_eq] using
    congrArg Iso.symm (unitNaturalityIso_comp p q eA eB eC)

end ChosenCaps

section Mapping

variable (H : A ⥤ᵖ B) {x y : A} (f : x ⟶ y)

example :
    H.mapSquare (λ_ f ≪≫ (ρ_ f).symm) =
      (unitNaturalityIso (H.map f) (H.mapId x) (H.mapId y)).symm := H.mapSquare_unit f

example :
    (H.mapSquare (λ_ f ≪≫ (ρ_ f).symm)).hom =
      (H.mapId x).hom ▷ H.map f ≫ (λ_ (H.map f)).hom ≫
        (ρ_ (H.map f)).inv ≫ H.map f ◁ (H.mapId y).inv := by
  rw [H.mapSquare_unit f]
  simp

example :
    (H.mapSquare (λ_ f ≪≫ (ρ_ f).symm)).inv =
      H.map f ◁ (H.mapId y).hom ≫ (ρ_ (H.map f)).hom ≫
        (λ_ (H.map f)).inv ≫ (H.mapId x).inv ▷ H.map f := by
  rw [H.mapSquare_unit f]
  simp

end Mapping

end CategoryTheory.Bicategory.UnitRegression
