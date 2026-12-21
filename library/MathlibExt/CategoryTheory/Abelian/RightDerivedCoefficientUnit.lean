/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Coefficient naturality of the ordinary derived unit

A natural transformation between additive functors commutes with the map to
their zeroth right-derived functors. The proof uses the same injective resolution
on both sides and its canonical cycle map. The computing isomorphisms also
identify the induced transformation in every degree.

For left-exact functors, the normalized zeroth comparison respects the original
coefficient transformation.
-/

@[expose] public noncomputable section

namespace CategoryTheory

open Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

namespace InjectiveResolution

/-- A coefficient transformation commutes with the cycle-valued resolution unit. -/
@[reassoc]
theorem toRightDerivedZero'_coefficient_naturality
    {M : C} (I : InjectiveResolution M) {F G : C ⥤ D}
    [F.Additive] [G.Additive] (α : F ⟶ G) :
    α.app M ≫ I.toRightDerivedZero' G =
      I.toRightDerivedZero' F ≫ HomologicalComplex.cyclesMap
        ((α.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex) 0 := by
  let KF := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let KG := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let a : KF ⟶ KG := (α.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex
  have hF : I.toRightDerivedZero' F ≫ KF.iCycles 0 = F.map (I.ι.f 0) :=
    I.toRightDerivedZero'_comp_iCycles F
  have hG : I.toRightDerivedZero' G ≫ KG.iCycles 0 = G.map (I.ι.f 0) :=
    I.toRightDerivedZero'_comp_iCycles G
  have hcycles : HomologicalComplex.cyclesMap a 0 ≫ KG.iCycles 0 =
      KF.iCycles 0 ≫ a.f 0 := HomologicalComplex.cyclesMap_i a 0
  have hα : (show F.obj M ⟶ KG.X 0 from F.map (I.ι.f 0) ≫ a.f 0) =
      (show F.obj M ⟶ KG.X 0 from α.app M ≫ G.map (I.ι.f 0)) :=
    α.naturality (I.ι.f 0)
  apply (cancel_mono (KG.iCycles 0)).mp
  calc
    (α.app M ≫ I.toRightDerivedZero' G) ≫ KG.iCycles 0 =
        α.app M ≫ (I.toRightDerivedZero' G ≫ KG.iCycles 0) := Category.assoc _ _ _
    _ = (show F.obj M ⟶ KG.X 0 from α.app M ≫ G.map (I.ι.f 0)) :=
      congrArg (fun f => α.app M ≫ f) hG
    _ = (show F.obj M ⟶ KG.X 0 from F.map (I.ι.f 0) ≫ a.f 0) :=
      hα.symm
    _ = (I.toRightDerivedZero' F ≫ KF.iCycles 0) ≫ a.f 0 :=
      congrArg (fun f => f ≫ a.f 0) hF.symm
    _ = I.toRightDerivedZero' F ≫ (KF.iCycles 0 ≫ a.f 0) := Category.assoc _ _ _
    _ = I.toRightDerivedZero' F ≫ (HomologicalComplex.cyclesMap a 0 ≫ KG.iCycles 0) :=
      congrArg (fun f => I.toRightDerivedZero' F ≫ f) hcycles.symm
    _ = (I.toRightDerivedZero' F ≫ HomologicalComplex.cyclesMap a 0) ≫ KG.iCycles 0 :=
      (Category.assoc _ _ _).symm

variable [HasInjectiveResolutions C]

/-- The coefficient map is computed by mapping the coefficient transformation
on a chosen injective resolution. -/
@[reassoc]
theorem rightDerived_coefficient_comp_model_hom
    {M : C} (I : InjectiveResolution M) {F G : C ⥤ D}
    [F.Additive] [G.Additive] (α : F ⟶ G) (n : ℕ) :
    (α.rightDerived n).app M ≫ (I.isoRightDerivedObj G n).hom =
      (I.isoRightDerivedObj F n).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
          ((α.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex) := by
  rw [I.rightDerived_app_eq α n]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The ordinary unit has its canonical cycle-and-homology expression after
postcomposing with any chosen resolution's computing isomorphism. -/
@[reassoc]
theorem toRightDerivedZero_app_comp_model_hom
    {M : C} (I : InjectiveResolution M) (F : C ⥤ D) [F.Additive] :
    F.toRightDerivedZero.app M ≫ (I.isoRightDerivedObj F 0).hom =
      I.toRightDerivedZero' F ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyπ 0 := by
  rw [I.toRightDerivedZero_eq F]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end InjectiveResolution

namespace NatTrans

variable [HasInjectiveResolutions C]

/-- The canonical ordinary derived unit is natural in the coefficient functor. -/
@[reassoc]
theorem toRightDerivedZero_coefficient_naturality_app
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) (M : C) :
    α.app M ≫ G.toRightDerivedZero.app M =
      F.toRightDerivedZero.app M ≫ (α.rightDerived 0).app M := by
  let I := injectiveResolution M
  let KF := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let KG := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let a : KF ⟶ KG := (α.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex
  let H := HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0
  let eF := I.isoRightDerivedObj F 0
  let eG := I.isoRightDerivedObj G 0
  have hF : F.toRightDerivedZero.app M ≫ eF.hom =
      I.toRightDerivedZero' F ≫ KF.homologyπ 0 :=
    I.toRightDerivedZero_app_comp_model_hom F
  have hG : G.toRightDerivedZero.app M ≫ eG.hom =
      I.toRightDerivedZero' G ≫ KG.homologyπ 0 :=
    I.toRightDerivedZero_app_comp_model_hom G
  have hcoef : α.app M ≫ I.toRightDerivedZero' G =
      I.toRightDerivedZero' F ≫ HomologicalComplex.cyclesMap a 0 :=
    I.toRightDerivedZero'_coefficient_naturality α
  have hπ : HomologicalComplex.cyclesMap a 0 ≫ KG.homologyπ 0 =
      KF.homologyπ 0 ≫ H.map a := (HomologicalComplex.homologyπ_naturality a 0).symm
  have hderived : (α.rightDerived 0).app M ≫ eG.hom = eF.hom ≫ H.map a :=
    I.rightDerived_coefficient_comp_model_hom α 0
  apply (cancel_mono eG.hom).mp
  calc
    (α.app M ≫ G.toRightDerivedZero.app M) ≫ eG.hom =
        α.app M ≫ (G.toRightDerivedZero.app M ≫ eG.hom) := Category.assoc _ _ _
    _ = α.app M ≫ (I.toRightDerivedZero' G ≫ KG.homologyπ 0) :=
      congrArg (fun f => α.app M ≫ f) hG
    _ = (α.app M ≫ I.toRightDerivedZero' G) ≫ KG.homologyπ 0 :=
      (Category.assoc _ _ _).symm
    _ = (I.toRightDerivedZero' F ≫ HomologicalComplex.cyclesMap a 0) ≫ KG.homologyπ 0 :=
      congrArg (fun f => f ≫ KG.homologyπ 0) hcoef
    _ = I.toRightDerivedZero' F ≫ (HomologicalComplex.cyclesMap a 0 ≫ KG.homologyπ 0) :=
      Category.assoc _ _ _
    _ = I.toRightDerivedZero' F ≫ (KF.homologyπ 0 ≫ H.map a) :=
      congrArg (fun f => I.toRightDerivedZero' F ≫ f) hπ
    _ = (I.toRightDerivedZero' F ≫ KF.homologyπ 0) ≫ H.map a :=
      (Category.assoc _ _ _).symm
    _ = (F.toRightDerivedZero.app M ≫ eF.hom) ≫ H.map a :=
      congrArg (fun f => f ≫ H.map a) hF.symm
    _ = F.toRightDerivedZero.app M ≫ (eF.hom ≫ H.map a) := Category.assoc _ _ _
    _ = F.toRightDerivedZero.app M ≫ ((α.rightDerived 0).app M ≫ eG.hom) :=
      congrArg (fun f => F.toRightDerivedZero.app M ≫ f) hderived.symm
    _ = (F.toRightDerivedZero.app M ≫ (α.rightDerived 0).app M) ≫ eG.hom :=
      (Category.assoc _ _ _).symm

/-- The preceding objectwise square is equality of natural transformations. -/
@[reassoc]
theorem toRightDerivedZero_coefficient_naturality
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) :
    α ≫ G.toRightDerivedZero = F.toRightDerivedZero ≫ α.rightDerived 0 := by
  ext M
  exact toRightDerivedZero_coefficient_naturality_app α M

/-- For left-exact coefficient functors, normalization of ordinary degree zero
commutes with the induced transformation. -/
@[reassoc]
theorem rightDerivedZeroIsoSelf_coefficient_naturality_app
    {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G] (α : F ⟶ G) (M : C) :
    (α.rightDerived 0).app M ≫ G.rightDerivedZeroIsoSelf.hom.app M =
      F.rightDerivedZeroIsoSelf.hom.app M ≫ α.app M := by
  have hcoef := toRightDerivedZero_coefficient_naturality_app α M
  have hF := F.rightDerivedZeroIsoSelf_inv_hom_id_app M
  have hG := G.rightDerivedZeroIsoSelf_inv_hom_id_app M
  apply (cancel_epi (F.toRightDerivedZero.app M)).mp
  calc
    F.toRightDerivedZero.app M ≫
        ((α.rightDerived 0).app M ≫ G.rightDerivedZeroIsoSelf.hom.app M) =
        (F.toRightDerivedZero.app M ≫ (α.rightDerived 0).app M) ≫
          G.rightDerivedZeroIsoSelf.hom.app M := (Category.assoc _ _ _).symm
    _ = (α.app M ≫ G.toRightDerivedZero.app M) ≫ G.rightDerivedZeroIsoSelf.hom.app M :=
      congrArg (fun f => f ≫ G.rightDerivedZeroIsoSelf.hom.app M) hcoef.symm
    _ = α.app M ≫ (G.toRightDerivedZero.app M ≫ G.rightDerivedZeroIsoSelf.hom.app M) :=
      Category.assoc _ _ _
    _ = α.app M ≫ 𝟙 _ := congrArg (fun f => α.app M ≫ f) hG
    _ = α.app M := Category.comp_id _
    _ = 𝟙 _ ≫ α.app M := (Category.id_comp _).symm
    _ = (F.toRightDerivedZero.app M ≫ F.rightDerivedZeroIsoSelf.hom.app M) ≫ α.app M :=
      congrArg (fun f => f ≫ α.app M) hF.symm
    _ = F.toRightDerivedZero.app M ≫ (F.rightDerivedZeroIsoSelf.hom.app M ≫ α.app M) :=
      Category.assoc _ _ _

/-- Degree-zero normalization is coefficient-natural before evaluating at an object. -/
@[reassoc]
theorem rightDerivedZeroIsoSelf_coefficient_naturality
    {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G] (α : F ⟶ G) :
    α.rightDerived 0 ≫ G.rightDerivedZeroIsoSelf.hom =
      F.rightDerivedZeroIsoSelf.hom ≫ α := by
  ext M
  exact rightDerivedZeroIsoSelf_coefficient_naturality_app α M

end NatTrans

end CategoryTheory
