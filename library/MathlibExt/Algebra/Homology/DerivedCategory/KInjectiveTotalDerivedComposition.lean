/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveModelTest
public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveRightDerived
public import MathlibExt.Algebra.Homology.KInjective.RightAdjoint
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition

/-!
# K-injective models and composition of total right-derived functors

The composition comparison is the universal transformation constructed from the
three total-derived units. If the first coefficient functor takes K-injective
complexes to K-injective complexes, these units are invertible on every source
model. Naturality and a model for each derived object give global invertibility.

An exact left adjoint supplies the required preservation condition for its right
adjoint. The complexes are indexed by all integers.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD uE vC vD vE wC wD wE wGC wGD

variable {C : Type uC} {D : Type uD} {E : Type uE}
  [Category.{vC} C] [Category.{vD} D] [Category.{vE} E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D] [HasDerivedCategory.{wE} E]
  [IsGrothendieckAbelian.{wGC} C] [IsGrothendieckAbelian.{wGD} D]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- Preservation of K-injective complexes makes the total-derived composition comparison
an isomorphism.

The comparison is the universal map `R(F ⋙ G) ⟶ RF ⋙ RG` defined from the three
derived units and the prolongation composition chart. Its invertibility is earned
from the hypothesis on images of K-injective complexes.
-/
theorem isIso_totalRightDerivedComposition_of_maps_kInjectives
    (hF : ∀ I : CochainComplex C ℤ, I.IsKInjective →
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).IsKInjective) :
    let c := ComplexShape.up ℤ
    let QC := DerivedCategory.Qh (C := C)
    let QD := DerivedCategory.Qh (C := D)
    let QE := DerivedCategory.Qh (C := E)
    let WC := HomotopyCategory.quasiIso C c
    let WD := HomotopyCategory.quasiIso D c
    let FF := F.mapHomotopyCategory c ⋙ QD
    let GG := G.mapHomotopyCategory c ⋙ QE
    let HH := (F ⋙ G).mapHomotopyCategory c ⋙ QE
    IsIso (natTransOfIsRightDerivedFunctorComp
      (mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) c) QC QD QE WC
      (FF.totalRightDerivedUnit QC WC) (GG.totalRightDerivedUnit QD WD)
      (HH.totalRightDerivedUnit QC WC)) := by
  let c := ComplexShape.up ℤ
  let QC := DerivedCategory.Qh (C := C)
  let QD := DerivedCategory.Qh (C := D)
  let QE := DerivedCategory.Qh (C := E)
  let WC := HomotopyCategory.quasiIso C c
  let WD := HomotopyCategory.quasiIso D c
  let FF := F.mapHomotopyCategory c ⋙ QD
  let GG := G.mapHomotopyCategory c ⋙ QE
  let HH := (F ⋙ G).mapHomotopyCategory c ⋙ QE
  let αF := FF.totalRightDerivedUnit QC WC
  let αG := GG.totalRightDerivedUnit QD WD
  let αH := HH.totalRightDerivedUnit QC WC
  let e := mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) c
  let τ := natTransOfIsRightDerivedFunctorComp e QC QD QE WC αF αG αH
  apply DerivedCategory.isIso_of_isIso_on_kInjective_models τ
  intro I hI
  letI : I.IsKInjective := hI
  let J := (F.mapHomologicalComplex c).obj I
  letI : J.IsKInjective := hF I hI
  let A := (HomotopyCategory.quotient C c).obj I
  let B := (HomotopyCategory.quotient D c).obj J
  let eI := (F.mapHomotopyCategoryFactors c).app I
  letI : IsIso (αF.app A) :=
    FF.isIso_rightDerivedUnit_app_of_isKInjective QC (FF.totalRightDerived QC WC) αF I
  letI : IsIso (αH.app A) :=
    HH.isIso_rightDerivedUnit_app_of_isKInjective QC (HH.totalRightDerived QC WC) αH I
  letI : IsIso (αG.app B) :=
    GG.isIso_rightDerivedUnit_app_of_isKInjective QD (GG.totalRightDerived QD WD) αG J
  letI : IsIso (αG.app ((F.mapHomotopyCategory c).obj A)) :=
    IsIso.of_isIso_fac_right (αG.naturality eI.hom).symm
  exact isIso_natTransOfIsRightDerivedFunctorComp_app e QC QD QE WC αF αG αH A

end CategoryTheory.Functor
