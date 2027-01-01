/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ExactFunctorPlusLocalization
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# An original coefficient transformation after exact source transport

Let `U : C ⥤ D` be exact and let `τ : F ⟶ U ⋙ G` be a transformation
of additive coefficient functors into an abelian category. The original
bounded homotopy transformation, the target derived unit and the native
exact-source localization comparison give a transformation out of `R⁺F`.
Native source right-derived descent supplies it and its unit equation.

The construction uses the existing derived functors and exact derived image.
It does not require `U` to preserve injectives or impose a cohomological
amplitude. The three category and derived-category universes are independent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe uC vC wC uD vD wD uE vE wE

namespace CategoryTheory.Functor

/-- The bounded composition comparison has the native unbounded inverse component
after applying the inclusion of bounded-below homotopy complexes. -/
theorem mapHomotopyCategoryPlusCompIso_inv_app_ι
    {C : Type uC} [Category.{vC} C] [Preadditive C]
    {D : Type uD} [Category.{vD} D] [Preadditive D]
    {E : Type uE} [Category.{vE} E] [Preadditive E]
    (U : C ⥤ D) [U.Additive] (G : D ⥤ E) [G.Additive]
    (B : HomotopyCategory.Plus C) :
    (HomotopyCategory.Plus.ι E).map
        ((mapHomotopyCategoryPlusCompIso (Iso.refl (U ⋙ G))).inv.app B) =
      (mapHomotopyCategoryCompIso (Iso.refl (U ⋙ G)) (.up ℤ)).inv.app
        ((HomotopyCategory.Plus.ι C).obj B) := by
  let S := U.mapHomotopyCategoryPlus ⋙ G.mapHomotopyCategoryPlus
  let T := (U ⋙ G).mapHomotopyCategoryPlus
  let W : (HomotopyCategory.Plus C ⥤ HomotopyCategory.Plus E) ⥤
      (HomotopyCategory.Plus C ⥤ HomotopyCategory E (.up ℤ)) :=
    (whiskeringRight (HomotopyCategory.Plus C) (HomotopyCategory.Plus E)
      (HomotopyCategory E (.up ℤ))).obj (HomotopyCategory.Plus.ι E)
  let hW : W.FullyFaithful :=
    (HomotopyCategory.plus E).fullyFaithfulι.whiskeringRight (HomotopyCategory.Plus C)
  let e : W.obj S ≅ W.obj T := isoWhiskerLeft (HomotopyCategory.Plus.ι C)
    (mapHomotopyCategoryCompIso (F := U) (G := G) (Iso.refl (U ⋙ G)) (.up ℤ))
  let eB : S ≅ T := mapHomotopyCategoryPlusCompIso (F := U) (G := G) (Iso.refl (U ⋙ G))
  have h : W.map eB.inv = e.inv := by
    change W.map (hW.preimage (X := T) (Y := S) e.inv) = e.inv
    exact hW.map_preimage (X := T) (Y := S) e.inv
  exact NatTrans.congr_app h B

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
variable {E : Type uE} [Category.{vE} E] [Abelian E]
variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
variable [HasDerivedCategory.{wE} E]
variable (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
variable (F : C ⥤ E) [F.Additive] (G : D ⥤ E) [G.Additive] (τ : F ⟶ U ⋙ G)

/-- The actual original transformation followed by the target unit, in
the native exact-source bounded localization coordinates. -/
def rightDerivedFunctorPlusExactSourceUnitData :
    F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ (U.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus) :=
  whiskerRight τ.mapHomotopyCategoryPlus DerivedCategory.Plus.Qh ≫
    (isoWhiskerRight
      (mapHomotopyCategoryPlusCompIso (Iso.refl (U ⋙ G))).symm
      DerivedCategory.Plus.Qh).hom ≫
    (associator U.mapHomotopyCategoryPlus G.mapHomotopyCategoryPlus
      DerivedCategory.Plus.Qh).hom ≫
    whiskerLeft U.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnith ≫
    (associator U.mapHomotopyCategoryPlus DerivedCategory.Plus.Qh
      G.rightDerivedFunctorPlus).inv ≫
    whiskerRight U.mapDerivedCategoryPlusFactorsh.inv G.rightDerivedFunctorPlus ≫
    (associator DerivedCategory.Plus.Qh U.mapDerivedCategoryPlus
      G.rightDerivedFunctorPlus).hom

/-- The native source universal property induces the actual transformation
`R⁺F ⟶ D⁺U ⋙ R⁺G` from the original `τ` and the target derived unit. -/
def rightDerivedFunctorPlusExactSourceTransformation :
    F.rightDerivedFunctorPlus ⟶ U.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus :=
  F.rightDerivedFunctorPlus.rightDerivedDesc F.rightDerivedFunctorPlusUnith
    (HomotopyCategory.Plus.quasiIso C) (U.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus)
    (rightDerivedFunctorPlusExactSourceUnitData U F G τ)

/-- The source unit retains the original transformation and target unit.
This is a conclusion of native right derivation, rather than a square premise. -/
theorem rightDerivedFunctorPlusExactSourceTransformation_unit :
    F.rightDerivedFunctorPlusUnith ≫ whiskerLeft DerivedCategory.Plus.Qh
        (rightDerivedFunctorPlusExactSourceTransformation U F G τ) =
      rightDerivedFunctorPlusExactSourceUnitData U F G τ := by
  exact F.rightDerivedFunctorPlus.rightDerived_fac _ _ _ _

/-- The original unit equation at the same bounded homotopy complex. -/
theorem rightDerivedFunctorPlusExactSourceTransformation_unit_app
    (K : HomotopyCategory.Plus C) :
    F.rightDerivedFunctorPlusUnith.app K ≫
        (rightDerivedFunctorPlusExactSourceTransformation U F G τ).app
          (DerivedCategory.Plus.Qh.obj K) =
      (rightDerivedFunctorPlusExactSourceUnitData U F G τ).app K := by
  exact F.rightDerivedFunctorPlus.rightDerived_fac_app _ _ _ _ K

end CategoryTheory.Functor
