/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.ContinuousGlobalSectionsRestriction
public import MathlibExt.CategoryTheory.Sites.UnboundedSheafRestrictionAmplitude
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Global-sections restriction on the unbounded derived category

The sections map first yields a map between the total derivations of sections
and of the composite restriction/sections functor. The composition comparison
then maps into the iterated derived functors. Both maps are constructed from original
units and the continuous site functor. They apply to full integer-indexed complexes.
No comparison isomorphism or homotopy-limit expression for an input is assumed.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SiteRestriction

open Limits

universe uC vC uD vD uA vA wJ wK wA

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (A : Type uA) [Category.{vA} A] [Abelian A]
  [EssentiallySmall.{vA} C] [EssentiallySmall.{vA} D]
  [IsGrothendieckAbelian.{vA} A]
  [HasSheafify ((equivSmallModel.{vA} C).inverse.inducedTopology J) A]
  [HasSheafify ((equivSmallModel.{vA} D).inverse.inducedTopology K) A]
  [HasDerivedCategory.{wJ} (Sheaf J A)] [HasDerivedCategory.{wK} (Sheaf K A)]
  [HasDerivedCategory.{wA} A]
  (f : C ⥤ D) [Functor.IsContinuous.{vA} f J K]

/-- Total right derivation of the original composite restriction/sections functor. -/
abbrev derivedCompositeSections : DerivedCategory (Sheaf K A) ⥤ DerivedCategory A :=
  ((f.sheafPushforwardContinuous A J K ⋙ SmallSiteDerivedSections.globalSections J A).
    mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso (Sheaf K A) (ComplexShape.up ℤ))

/-- The original sections restriction, mapped to homotopy categories and localization. -/
def homotopySectionsNatTrans :
    (SmallSiteDerivedSections.globalSections K A).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶
    (f.sheafPushforwardContinuous A J K ⋙ SmallSiteDerivedSections.globalSections J A).
      mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh :=
  Functor.whiskerRight ((sectionsNatTrans J K A f).mapHomotopyCategory (ComplexShape.up ℤ))
    DerivedCategory.Qh

/-- Derive the sections map into the derived composite functor. -/
def sectionsToDerivedComposite :
    SmallSiteDerivedSections.totalDerivedSections K A ⟶ derivedCompositeSections J K A f :=
  Functor.rightDerivedNatTrans _ _
    (((SmallSiteDerivedSections.globalSections K A).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso (Sheaf K A) (ComplexShape.up ℤ)))
    (((f.sheafPushforwardContinuous A J K ⋙ SmallSiteDerivedSections.globalSections J A).
      mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso (Sheaf K A) (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso (Sheaf K A) (ComplexShape.up ℤ))
    (homotopySectionsNatTrans J K A f)

/-- The original total-derived units satisfy the restriction map characteristic. -/
lemma sectionsToDerivedComposite_unit (H : HomotopyCategory (Sheaf K A) (ComplexShape.up ℤ)) :
    (((SmallSiteDerivedSections.globalSections K A).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso (Sheaf K A) (ComplexShape.up ℤ))).app H ≫
      (sectionsToDerivedComposite J K A f).app (DerivedCategory.Qh.obj H) =
    (homotopySectionsNatTrans J K A f).app H ≫
      (((f.sheafPushforwardContinuous A J K ⋙ SmallSiteDerivedSections.globalSections J A).
        mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
          DerivedCategory.Qh (HomotopyCategory.quasiIso (Sheaf K A) (ComplexShape.up ℤ))).app H :=
  Functor.rightDerivedNatTrans_app _ _ _ _ _ _ H

/-- Right-derived composition gives a map into iterated restriction and sections. -/
def derivedCompositeComparison : derivedCompositeSections J K A f ⟶
    derivedRestriction J K A f ⋙ SmallSiteDerivedSections.totalDerivedSections J A := by
  let R := f.sheafPushforwardContinuous A J K
  let Γ := SmallSiteDerivedSections.globalSections J A
  let QK := DerivedCategory.Qh (C := Sheaf K A)
  let QJ := DerivedCategory.Qh (C := Sheaf J A)
  let QA := DerivedCategory.Qh (C := A)
  let WK := HomotopyCategory.quasiIso (Sheaf K A) (ComplexShape.up ℤ)
  let WJ := HomotopyCategory.quasiIso (Sheaf J A) (ComplexShape.up ℤ)
  exact Functor.natTransOfIsRightDerivedFunctorComp
    (Functor.mapHomotopyCategoryCompIso (Iso.refl (R ⋙ Γ)) (ComplexShape.up ℤ))
    QK QJ QA WK
    ((R.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ QJ).totalRightDerivedUnit QK WK)
    ((Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ QA).totalRightDerivedUnit QJ WJ)
    (((R ⋙ Γ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ QA).totalRightDerivedUnit QK WK)

/-- Canonical restriction from total derived sections to iterated derived restriction/sections. -/
def totalDerivedSectionsRestriction : SmallSiteDerivedSections.totalDerivedSections K A ⟶
    derivedRestriction J K A f ⋙ SmallSiteDerivedSections.totalDerivedSections J A :=
  sectionsToDerivedComposite J K A f ≫ derivedCompositeComparison J K A f

end CategoryTheory.SiteRestriction
