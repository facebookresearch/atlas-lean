/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedInjectiveRightDerivedPlusComparison
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Injective resolutions in the bounded-below derived category

Let I be an injective resolution of X in an abelian category C with enough
injectives, and let F : C → D be an additive functor to an abelian category.
Extending I by zero to integer degrees gives a bounded-below complex I and
a quasi-isomorphism X[0] → I. The derived unit at I identifies F(I) with
R⁺F(X[0]). The resulting isomorphisms preserve the augmentation and are
natural in strict resolution maps, on complexes and in every cohomology
degree. The construction uses the cochain and homotopy quotient isomorphisms.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.InjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

/-- The single cochain complex X[0], viewed as a bounded-below complex. -/
def singlePlusInput (X : C) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj X, ⟨0, inferInstance⟩⟩

/-- The map X[0] → Y[0] induced by a morphism X → Y. -/
def singlePlusInputMap {X Y : C} (f : X ⟶ Y) : singlePlusInput X ⟶ singlePlusInput Y :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map f)

/-- The resolution extended by zero to integer degrees, viewed as a bounded-below complex. -/
def cochainPlusModel {X : C} (I : InjectiveResolution X) : CochainComplex.Plus C :=
  ⟨I.cochainComplex, ⟨0, inferInstance⟩⟩

/-- The augmentation X[0] → I of the extended injective resolution. -/
def plusModelUnit {X : C} (I : InjectiveResolution X) : singlePlusInput X ⟶ I.cochainPlusModel :=
  ObjectProperty.homMk I.ι'

instance {X : C} (I : InjectiveResolution X) : QuasiIso I.plusModelUnit.hom :=
  inferInstanceAs (QuasiIso I.ι')

instance {X : C} (I : InjectiveResolution X) (n : ℤ) : Injective (I.cochainPlusModel.obj.X n) :=
  inferInstanceAs (Injective (I.cochainComplex.X n))

/-- Localization inverts the augmentation of an injective resolution. -/
instance localizedPlusModelUnit_isIso {X : C} (I : InjectiveResolution X) :
    IsIso (DerivedCategory.Plus.Q.map I.plusModelUnit) :=
  Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) I.plusModelUnit (by
    change QuasiIso I.ι'
    infer_instance)

/-- The map of extended bounded-below complexes induced by a strict resolution map. -/
def plusModelMap {X Y : C} {I : InjectiveResolution X} {J : InjectiveResolution Y}
    {f : X ⟶ Y} (φ : InjectiveResolution.Hom I J f) : I.cochainPlusModel ⟶ J.cochainPlusModel :=
  ObjectProperty.homMk φ.hom'

/-- A strict resolution map commutes with the augmentations and the map of single complexes. -/
@[reassoc]
theorem plusModelUnit_naturality {X Y : C} {I : InjectiveResolution X} {J : InjectiveResolution Y}
    {f : X ⟶ Y} (φ : InjectiveResolution.Hom I J f) :
    I.plusModelUnit ≫ plusModelMap φ = singlePlusInputMap f ≫ J.plusModelUnit := by
  ext : 1
  exact φ.ι'_comp_hom'

/-- The localization of the single cochain complex is the single object in the bounded-below
derived category. -/
def singlePlusInputIso (X : C) :
    DerivedCategory.Plus.Q.obj (singlePlusInput X) ≅ (DerivedCategory.Plus.singleFunctor C 0).obj X :=
  (DerivedCategory.Plus.ι (C := C)).preimageIso ((DerivedCategory.singleFunctorIsoCompQ C 0).symm.app X)

/-- After inclusion into the derived category, the single-object comparison equals the
single-functor localization isomorphism. -/
theorem singlePlusInputIso_hom (X : C) :
    (DerivedCategory.Plus.ι (C := C)).map (singlePlusInputIso X).hom =
      (DerivedCategory.singleFunctorIsoCompQ C 0).inv.app X :=
  (DerivedCategory.Plus.ι (C := C)).map_preimage _

/-- After inclusion into the derived category, the inverse comparison equals the inverse
single-functor localization isomorphism. -/
theorem singlePlusInputIso_inv (X : C) :
    (DerivedCategory.Plus.ι (C := C)).map (singlePlusInputIso X).inv =
      (DerivedCategory.singleFunctorIsoCompQ C 0).hom.app X := by
  let e := (DerivedCategory.singleFunctorIsoCompQ C 0).app X
  let j := (DerivedCategory.Plus.ι (C := C)).mapIso (singlePlusInputIso X)
  change j.inv = e.hom
  apply (cancel_mono e.inv).1
  have hj : j.hom = e.inv := singlePlusInputIso_hom X
  have h₁ : j.inv ≫ e.inv = j.inv ≫ j.hom :=
    congrArg (fun k => j.inv ≫ k) hj.symm
  have h₂ : j.inv ≫ j.hom = 𝟙 ((DerivedCategory.singleFunctor C 0).obj X) :=
    j.inv_hom_id
  have h₃ : e.hom ≫ e.inv = 𝟙 ((DerivedCategory.singleFunctor C 0).obj X) :=
    e.hom_inv_id
  exact Eq.trans h₁ (Eq.trans h₂ h₃.symm)

/-- The single-object comparison is natural in morphisms of X. -/
@[reassoc]
theorem singlePlusInputIso_naturality {X Y : C} (f : X ⟶ Y) :
    DerivedCategory.Plus.Q.map (singlePlusInputMap f) ≫ (singlePlusInputIso Y).hom =
      (singlePlusInputIso X).hom ≫ (DerivedCategory.Plus.singleFunctor C 0).map f := by
  apply (DerivedCategory.Plus.ι (C := C)).map_injective
  simp only [Functor.map_comp, singlePlusInputIso_hom]
  change DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map f) ≫
    (DerivedCategory.singleFunctorIsoCompQ C 0).inv.app Y =
      (DerivedCategory.singleFunctorIsoCompQ C 0).inv.app X ≫ (DerivedCategory.singleFunctor C 0).map f
  exact (DerivedCategory.singleFunctorIsoCompQ C 0).inv.naturality f

variable {X : C} (I : InjectiveResolution X) (F : C ⥤ D) [F.Additive]

/-- The extended injective resolution gives F(I) ≅ R⁺F(X[0]) in the bounded-below derived
category. -/
def plusSingleModelIso :
    DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj I.cochainPlusModel) ≅
      F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X) :=
  F.boundedInjectiveModelDerivedPlusIso I.plusModelUnit ≪≫
    F.rightDerivedFunctorPlus.mapIso (singlePlusInputIso X)

/-- The comparison sends F(X[0] → I) to the derived unit, followed by the single-object isomorphism.
-/
@[reassoc]
theorem plusSingleModelIso_unit :
    DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map I.plusModelUnit) ≫ (I.plusSingleModelIso F).hom =
      F.rightDerivedFunctorPlusUnit.app (singlePlusInput X) ≫
        F.rightDerivedFunctorPlus.map (singlePlusInputIso X).hom := by
  simp only [plusSingleModelIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, F.boundedInjectiveModelDerivedPlusIso_unit]

/-- The injective resolution gives Hⁿ(F(I)) ≅ Hⁿ(R⁺F(X[0])) for every integer n. -/
def plusSingleModelCohomologyIso (n : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex).homology n ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X)) :=
  F.boundedInjectiveModelRightDerivedPlusCohomologyIso I.plusModelUnit n ≪≫
    (DerivedCategory.Plus.homologyFunctor D n).mapIso
      (F.rightDerivedFunctorPlus.mapIso (singlePlusInputIso X))

/-- The cohomology comparison is induced by the same isomorphism in the bounded derived category. -/
theorem plusSingleModelCohomologyIso_hom (n : ℤ) :
    (I.plusSingleModelCohomologyIso F n).hom =
      (DerivedCategory.homologyFunctorFactors D n).inv.app
          ((F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map (I.plusSingleModelIso F).hom := by
  let H := DerivedCategory.Plus.homologyFunctor D n
  let R := F.rightDerivedFunctorPlus
  let v := F.boundedInjectiveModelRightDerivedPlusCohomologyIso I.plusModelUnit n
  let j := F.boundedInjectiveModelDerivedPlusIso I.plusModelUnit
  let e := R.mapIso (singlePlusInputIso X)
  let q := (DerivedCategory.homologyFunctorFactors D n).inv.app
    ((F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex)
  have hv : v.hom = q ≫ H.map j.hom := rfl
  have h₁ : (I.plusSingleModelCohomologyIso F n).hom = v.hom ≫ H.map e.hom := rfl
  have h₂ : v.hom ≫ H.map e.hom = (q ≫ H.map j.hom) ≫ H.map e.hom :=
    congrArg (fun z => z ≫ H.map e.hom) hv
  have h₃ : (q ≫ H.map j.hom) ≫ H.map e.hom = q ≫ H.map j.hom ≫ H.map e.hom :=
    Category.assoc q (H.map j.hom) (H.map e.hom)
  have h₄ : q ≫ H.map j.hom ≫ H.map e.hom = q ≫ H.map (I.plusSingleModelIso F).hom :=
    congrArg (fun z => q ≫ z) (H.map_comp j.hom e.hom).symm
  exact Eq.trans h₁ (Eq.trans h₂ (Eq.trans h₃ h₄))

/-- The cohomology map of the augmentation gives the cohomology unit, followed by the single-object
isomorphism. -/
@[reassoc]
theorem plusSingleModelCohomologyIso_unit (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map I.ι') n ≫
        (I.plusSingleModelCohomologyIso F n).hom =
      F.rightDerivedPlusCohomologyUnit (singlePlusInput X) n ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map (singlePlusInputIso X).hom) := by
  let G := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n
  let v := homologyMap ((F.mapHomologicalComplex (.up ℤ)).map I.ι') n
  let j := F.boundedInjectiveModelRightDerivedPlusCohomologyIso I.plusModelUnit n
  let t := G.map (singlePlusInputIso X).hom
  have hu : v ≫ j.hom = F.rightDerivedPlusCohomologyUnit (singlePlusInput X) n :=
    F.boundedInjectiveModelRightDerivedPlusCohomologyIso_unit I.plusModelUnit n
  calc
    v ≫ (I.plusSingleModelCohomologyIso F n).hom = v ≫ j.hom ≫ t := rfl
    _ = (v ≫ j.hom) ≫ t := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun z => z ≫ t) hu

/-- The comparison in the bounded-below derived category is natural in strict
injective-resolution maps over X → Y. -/
@[reassoc]
theorem plusSingleModelIso_naturality {Y : C} (J : InjectiveResolution Y)
    (f : X ⟶ Y) (φ : InjectiveResolution.Hom I J f) :
    DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map (plusModelMap φ)) ≫ (J.plusSingleModelIso F).hom =
      (I.plusSingleModelIso F).hom ≫ F.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.singleFunctor C 0).map f) := by
  simp only [plusSingleModelIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, F.boundedInjectiveModelDerivedPlusIso_naturality I.plusModelUnit J.plusModelUnit
    (singlePlusInputMap f) (plusModelMap φ) (plusModelUnit_naturality φ), Category.assoc,
    ← Functor.map_comp, singlePlusInputIso_naturality, Functor.map_comp, ← Category.assoc]

/-- The cohomology comparison is natural in strict injective-resolution maps over X → Y. -/
@[reassoc]
theorem plusSingleModelCohomologyIso_naturality {Y : C} (J : InjectiveResolution Y)
    (f : X ⟶ Y) (φ : InjectiveResolution.Hom I J f) (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ.hom') n ≫
        (J.plusSingleModelCohomologyIso F n).hom =
      (I.plusSingleModelCohomologyIso F n).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f)) := by
  let G := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n
  let v := homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ.hom') n
  let j := F.boundedInjectiveModelRightDerivedPlusCohomologyIso I.plusModelUnit n
  let k := F.boundedInjectiveModelRightDerivedPlusCohomologyIso J.plusModelUnit n
  let p := DerivedCategory.Plus.Q.map (singlePlusInputMap f)
  let a := (singlePlusInputIso X).hom
  let b := (singlePlusInputIso Y).hom
  let q := (DerivedCategory.Plus.singleFunctor C 0).map f
  have hn : v ≫ k.hom = j.hom ≫ G.map p :=
    F.boundedInjectiveModelRightDerivedPlusCohomologyIso_naturality I.plusModelUnit
      J.plusModelUnit (singlePlusInputMap f) (plusModelMap φ) (plusModelUnit_naturality φ) n
  have hs : G.map p ≫ G.map b = G.map a ≫ G.map q :=
    Eq.trans (G.map_comp p b).symm
      (Eq.trans (congrArg G.map (singlePlusInputIso_naturality f)) (G.map_comp a q))
  have h₁ : v ≫ (J.plusSingleModelCohomologyIso F n).hom = v ≫ k.hom ≫ G.map b := rfl
  have h₂ : v ≫ k.hom ≫ G.map b = (v ≫ k.hom) ≫ G.map b :=
    (Category.assoc v k.hom (G.map b)).symm
  have h₃ : (v ≫ k.hom) ≫ G.map b = (j.hom ≫ G.map p) ≫ G.map b :=
    congrArg (fun z => z ≫ G.map b) hn
  have h₄ : (j.hom ≫ G.map p) ≫ G.map b = j.hom ≫ G.map p ≫ G.map b :=
    Category.assoc j.hom (G.map p) (G.map b)
  have h₅ : j.hom ≫ G.map p ≫ G.map b = j.hom ≫ G.map a ≫ G.map q :=
    congrArg (fun z => j.hom ≫ z) hs
  have h₆ : j.hom ≫ G.map a ≫ G.map q = (I.plusSingleModelCohomologyIso F n).hom ≫ G.map q :=
    (Category.assoc j.hom (G.map a) (G.map q)).symm
  exact Eq.trans h₁ (Eq.trans h₂ (Eq.trans h₃ (Eq.trans h₄ (Eq.trans h₅ h₆))))

/-- The bounded-below homotopy class of the extended injective resolution. -/
def homotopyPlusModel : HomotopyCategory.Plus C :=
  (HomotopyCategory.Plus.quotient C).obj I.cochainPlusModel

/-- The single object is isomorphic to the localized homotopy class of its injective resolution. -/
def singleHomotopyModelIso : (DerivedCategory.Plus.singleFunctor C 0).obj X ≅
    DerivedCategory.Plus.Qh.obj I.homotopyPlusModel :=
  (singlePlusInputIso X).symm ≪≫ asIso (DerivedCategory.Plus.Q.map I.plusModelUnit) ≪≫
    ((DerivedCategory.Plus.quotientCompQhIso C).app I.cochainPlusModel).symm

/-- The derived unit is invertible on the extended injective resolution. -/
instance plusModelUnit_isIso : IsIso (F.rightDerivedFunctorPlusUnit.app I.cochainPlusModel) := by
  rw [← F.boundedInjectiveModelDerivedPlusIso_localizedUnit I.plusModelUnit]
  infer_instance

/-- The derived unit on the homotopy class, expressed through the cochain quotient isomorphisms. -/
def homotopyModelUnitIso :
    DerivedCategory.Plus.Qh.obj (F.mapHomotopyCategoryPlus.obj I.homotopyPlusModel) ≅
      F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj I.homotopyPlusModel) :=
  (DerivedCategory.Plus.quotientCompQhIso D).app (F.mapCochainComplexPlus.obj I.cochainPlusModel) ≪≫
    asIso (F.rightDerivedFunctorPlusUnit.app I.cochainPlusModel) ≪≫
    (F.rightDerivedFunctorPlus.mapIso
      ((DerivedCategory.Plus.quotientCompQhIso C).app I.cochainPlusModel)).symm

private theorem homotopyModelUnitIso_components :
    (I.homotopyModelUnitIso F).hom =
      (DerivedCategory.Plus.quotientCompQhIso D).hom.app
        (F.mapCochainComplexPlus.obj I.cochainPlusModel) ≫
      F.rightDerivedFunctorPlusUnit.app I.cochainPlusModel ≫
        F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.quotientCompQhIso C).inv.app I.cochainPlusModel) := by
  let e := (DerivedCategory.Plus.quotientCompQhIso C).app I.cochainPlusModel
  let d := (DerivedCategory.Plus.quotientCompQhIso D).app
    (F.mapCochainComplexPlus.obj I.cochainPlusModel)
  let R := F.rightDerivedFunctorPlus
  let u := F.rightDerivedFunctorPlusUnit.app I.cochainPlusModel
  change (d ≪≫ asIso u ≪≫ (R.mapIso e).symm).hom = d.hom ≫ u ≫ R.map e.inv
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Functor.mapIso_inv, Category.assoc]

/-- The isomorphism obtained from the cochain unit equals the unit on the homotopy class. -/
theorem homotopyModelUnitIso_hom :
    (I.homotopyModelUnitIso F).hom = F.rightDerivedFunctorPlusUnith.app I.homotopyPlusModel := by
  let R := F.rightDerivedFunctorPlus
  let e := (DerivedCategory.Plus.quotientCompQhIso C).app I.cochainPlusModel
  let d := (DerivedCategory.Plus.quotientCompQhIso D).app
    (F.mapCochainComplexPlus.obj I.cochainPlusModel)
  let u := F.rightDerivedFunctorPlusUnit.app I.cochainPlusModel
  let t := F.rightDerivedFunctorPlusUnith.app I.homotopyPlusModel
  let A := ((HomotopyCategory.Plus.quotient C) ⋙ F.mapHomotopyCategoryPlus).obj I.cochainPlusModel
  let QD : HomotopyCategory.Plus D ⥤ DerivedCategory.Plus D := DerivedCategory.Plus.Qh
  let w : QD.obj A ⟶ QD.obj A := QD.map (𝟙 A)
  have hApp :
      F.rightDerivedFunctorPlusUnit.app I.cochainPlusModel =
        (DerivedCategory.Plus.quotientCompQhIso D).inv.app
          (F.mapCochainComplexPlus.obj I.cochainPlusModel) ≫
        DerivedCategory.Plus.Qh.map
          (𝟙 ((HomotopyCategory.Plus.quotient C ⋙ F.mapHomotopyCategoryPlus).obj
            I.cochainPlusModel)) ≫
        F.rightDerivedFunctorPlusUnith.app
          ((HomotopyCategory.Plus.quotient C).obj I.cochainPlusModel) ≫
        F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.quotientCompQhIso C).hom.app I.cochainPlusModel) := by
    simpa only [Functor.quotientCompMapHomotopyCategoryPlusIso, Iso.refl_inv,
      NatTrans.id_app, Category.id_comp, Category.comp_id, Category.assoc]
      using F.rightDerivedFunctorPlusUnit_app I.cochainPlusModel
  have hComponent :
      F.rightDerivedFunctorPlusUnith.app
        ((HomotopyCategory.Plus.quotient C).obj I.cochainPlusModel) = t := rfl
  have hNative : u = d.inv ≫ w ≫ t ≫ R.map e.hom :=
    Eq.trans hApp (congrArg (fun z => d.inv ≫ w ≫ z ≫ R.map e.hom) hComponent)
  have hw : w = 𝟙 (QD.obj A) := QD.map_id A
  have hErase : w ≫ t ≫ R.map e.hom = t ≫ R.map e.hom :=
    Eq.trans
      (congrArg (fun z : QD.obj A ⟶ QD.obj A => z ≫ t ≫ R.map e.hom) hw)
      (Category.id_comp (t ≫ R.map e.hom))
  have hu : u = d.inv ≫ t ≫ R.map e.hom :=
    Eq.trans hNative (congrArg (fun z => d.inv ≫ z) hErase)
  let B := R.obj (DerivedCategory.Plus.Qh.obj I.homotopyPlusModel)
  have he : R.map e.hom ≫ R.map e.inv = 𝟙 B := (R.mapIso e).hom_inv_id
  have h₁ : (I.homotopyModelUnitIso F).hom = d.hom ≫ u ≫ R.map e.inv :=
    homotopyModelUnitIso_components I F
  have h₂ : d.hom ≫ u ≫ R.map e.inv = d.hom ≫ (d.inv ≫ t ≫ R.map e.hom) ≫ R.map e.inv :=
    congrArg (fun z => d.hom ≫ z ≫ R.map e.inv) hu
  have h₃ : d.hom ≫ (d.inv ≫ t ≫ R.map e.hom) ≫ R.map e.inv =
      d.hom ≫ d.inv ≫ t ≫ R.map e.hom ≫ R.map e.inv :=
    Eq.trans
      (congrArg (fun z => d.hom ≫ z)
        (Category.assoc d.inv (t ≫ R.map e.hom) (R.map e.inv)))
      (congrArg (fun z => d.hom ≫ d.inv ≫ z)
        (Category.assoc t (R.map e.hom) (R.map e.inv)))
  have h₄ : d.hom ≫ d.inv ≫ t ≫ R.map e.hom ≫ R.map e.inv =
      t ≫ R.map e.hom ≫ R.map e.inv :=
    d.hom_inv_id_assoc (t ≫ R.map e.hom ≫ R.map e.inv)
  have h₅ : t ≫ R.map e.hom ≫ R.map e.inv = t ≫ 𝟙 B :=
    congrArg (fun z => t ≫ z) he
  exact Eq.trans h₁ (Eq.trans h₂ (Eq.trans h₃ (Eq.trans h₄ (Eq.trans h₅ (Category.comp_id t)))))

instance homotopyModelUnit_isIso : IsIso (F.rightDerivedFunctorPlusUnith.app I.homotopyPlusModel) := by
  rw [← I.homotopyModelUnitIso_hom F]
  infer_instance

/-- Comparison through the localized resolution recovers the homotopy unit after the quotient
isomorphism. -/
@[reassoc]
theorem plusSingleModelIso_homotopyUnit :
    (I.plusSingleModelIso F).hom ≫ F.rightDerivedFunctorPlus.map I.singleHomotopyModelIso.hom =
      (DerivedCategory.Plus.quotientCompQhIso D).inv.app (F.mapCochainComplexPlus.obj I.cochainPlusModel) ≫
        F.rightDerivedFunctorPlusUnith.app I.homotopyPlusModel := by
  let R := F.rightDerivedFunctorPlus
  let e := singlePlusInputIso X
  let q := DerivedCategory.Plus.Q.map I.plusModelUnit
  let c := (DerivedCategory.Plus.quotientCompQhIso C).app I.cochainPlusModel
  let d := (DerivedCategory.Plus.quotientCompQhIso D).app
    (F.mapCochainComplexPlus.obj I.cochainPlusModel)
  let j := F.boundedInjectiveModelDerivedPlusIso I.plusModelUnit
  let u := F.rightDerivedFunctorPlusUnit.app I.cochainPlusModel
  let t := F.rightDerivedFunctorPlusUnith.app I.homotopyPlusModel
  let v := I.singleHomotopyModelIso.hom
  have hc : v = e.inv ≫ q ≫ c.inv := by
    change (e.symm ≪≫ asIso q ≪≫ c.symm).hom = _
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  have hcancel : e.hom ≫ v = q ≫ c.inv :=
    Eq.trans (congrArg (fun z => e.hom ≫ z) hc) (e.hom_inv_id_assoc (q ≫ c.inv))
  have hu : j.hom ≫ R.map q = u :=
    F.boundedInjectiveModelDerivedPlusIso_localizedUnit I.plusModelUnit
  have hUnit : d.hom ≫ u ≫ R.map c.inv = t :=
    Eq.trans (homotopyModelUnitIso_components I F).symm (I.homotopyModelUnitIso_hom F)
  have hEnd : u ≫ R.map c.inv = d.inv ≫ t := by
    apply (cancel_epi d.hom).1
    exact Eq.trans hUnit (d.hom_inv_id_assoc t).symm
  have h₁ : (I.plusSingleModelIso F).hom ≫ R.map v = (j.hom ≫ R.map e.hom) ≫ R.map v := rfl
  have h₂ : (j.hom ≫ R.map e.hom) ≫ R.map v = j.hom ≫ R.map e.hom ≫ R.map v :=
    Category.assoc j.hom (R.map e.hom) (R.map v)
  have h₃ : j.hom ≫ R.map e.hom ≫ R.map v = j.hom ≫ R.map (e.hom ≫ v) :=
    congrArg (fun z => j.hom ≫ z) (R.map_comp e.hom v).symm
  have h₄ : j.hom ≫ R.map (e.hom ≫ v) = j.hom ≫ R.map (q ≫ c.inv) :=
    congrArg (fun z => j.hom ≫ R.map z) hcancel
  have h₅ : j.hom ≫ R.map (q ≫ c.inv) = j.hom ≫ R.map q ≫ R.map c.inv :=
    congrArg (fun z => j.hom ≫ z) (R.map_comp q c.inv)
  have h₆ : j.hom ≫ R.map q ≫ R.map c.inv = (j.hom ≫ R.map q) ≫ R.map c.inv :=
    (Category.assoc j.hom (R.map q) (R.map c.inv)).symm
  have h₇ : (j.hom ≫ R.map q) ≫ R.map c.inv = u ≫ R.map c.inv :=
    congrArg (fun z => z ≫ R.map c.inv) hu
  exact Eq.trans (Eq.trans h₁ (Eq.trans h₂ (Eq.trans h₃ h₄)))
    (Eq.trans h₅ (Eq.trans h₆ (Eq.trans h₇ hEnd)))

end CategoryTheory.InjectiveResolution
