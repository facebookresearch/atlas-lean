/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedCochainUnit
public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedTermwiseInjectiveModel

/-!
# Unbounded cochain units and K-injective model comparisons

The model comparison is the derived image of the model map followed by the
inverse unit at the K-injective target. This computes the unit at an arbitrary
cochain source and gives naturality for compatible maps of model diagrams.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uC vC uD vD wC wD w

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

set_option quotPrecheck false in
local notation "FH" => F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
set_option quotPrecheck false in
local notation "W" => HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
set_option quotPrecheck false in
local notation "RF" => (FH).totalRightDerived DerivedCategory.Qh W
set_option quotPrecheck false in
local notation "uF" => (FH).totalRightDerivedUnit DerivedCategory.Qh W

/-- The model comparison is the inverse unit at the target after mapping the
chosen quasi-isomorphism into the derived category. -/
lemma totalRightDerivedObjIsoOfKInjectiveModel_hom_inv_cochainUnit
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom =
      (RF).map (DerivedCategory.Q.map q) ≫ CategoryTheory.inv (F.totalRightDerivedCochainUnit.app I)
        := by
  letI : IsIso ((uF).app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)) :=
    isIso_rightDerivedUnit_app_of_isKInjective FH DerivedCategory.Qh RF uF I
  let source : DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≅
      (FH).obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) :=
    (DerivedCategory.quotientCompQhIso D).symm.app _ ≪≫
      DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).symm.app I)
  let e := source ≪≫ asIso ((uF).app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)) ≪≫
    (RF).mapIso ((DerivedCategory.quotientCompQhIso C).app I)
  have hu : F.totalRightDerivedCochainUnit.app I = e.hom := by
    simp only [F.totalRightDerivedCochainUnit_app, e, source, Iso.trans_hom,
      Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, asIso_hom, Category.assoc]
  have he : (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom =
      (RF).map (DerivedCategory.Q.map q) ≫ e.inv := by
    simp only [totalRightDerivedObjIsoOfKInjectiveModel, e, source, Iso.trans_hom,
      Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom, Iso.app_hom,
      Iso.app_inv, asIso_hom, asIso_inv, Category.assoc]
  have hcomp : F.totalRightDerivedCochainUnit.app I ≫ e.inv = 𝟙 _ := by
    let A := DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    let B := (RF).obj (DerivedCategory.Q.obj I)
    change (F.totalRightDerivedCochainUnit.app I ≫ e.inv : A ⟶ A) = 𝟙 A
    exact (congrArg (fun g : A ⟶ B => g ≫ e.inv) hu).trans e.hom_inv_id
  have hinv : CategoryTheory.inv (F.totalRightDerivedCochainUnit.app I) = e.inv :=
    IsIso.inv_eq_of_hom_inv_id hcomp
  rw [he, hinv]

/-- The cochain unit followed by its model comparison is the mapped model map. -/
@[reassoc]
lemma totalRightDerivedObjIsoOfKInjectiveModel_cochainUnit
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    F.totalRightDerivedCochainUnit.app K ≫
        (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom =
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q) := by
  rw [F.totalRightDerivedObjIsoOfKInjectiveModel_hom_inv_cochainUnit]
  exact F.totalRightDerivedCochainUnit_map_to_kInjective q

/-- Compatible maps of unbounded cochain model diagrams commute with the model
comparisons. -/
@[reassoc]
lemma totalRightDerivedObjIsoOfKInjectiveModel_hom_naturality_unbounded
    (K I L J : CochainComplex C ℤ)
    (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective]
    (r : L ⟶ J) (hr : QuasiIso r) [J.IsKInjective]
    (f : K ⟶ L) (m : I ⟶ J) (hm : q ≫ m = f ≫ r) :
    (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map m) =
      (RF).map (DerivedCategory.Q.map f) ≫
        (F.totalRightDerivedObjIsoOfKInjectiveModel L J r hr).hom := by
  have hi : CategoryTheory.inv (F.totalRightDerivedCochainUnit.app I) ≫
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map m) =
      (RF).map (DerivedCategory.Q.map m) ≫ CategoryTheory.inv (F.totalRightDerivedCochainUnit.app J)
        := by
    apply (cancel_epi (F.totalRightDerivedCochainUnit.app I)).1
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp,
      ← F.totalRightDerivedCochainUnit_naturality_assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hq := congrArg (fun z => (RF).map (DerivedCategory.Q.map z)) hm
  simp only [Functor.map_comp] at hq
  rw [F.totalRightDerivedObjIsoOfKInjectiveModel_hom_inv_cochainUnit,
    F.totalRightDerivedObjIsoOfKInjectiveModel_hom_inv_cochainUnit]
  simp only [Category.assoc]
  rw [hi, ← Category.assoc, hq, Category.assoc]

/-- The inverse model comparisons commute with compatible maps of unbounded
cochain model diagrams. -/
@[reassoc]
lemma totalRightDerivedObjIsoOfKInjectiveModel_inv_naturality_unbounded
    (K I L J : CochainComplex C ℤ)
    (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective]
    (r : L ⟶ J) (hr : QuasiIso r) [J.IsKInjective]
    (f : K ⟶ L) (m : I ⟶ J) (hm : q ≫ m = f ≫ r) :
    DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map m) ≫
        (F.totalRightDerivedObjIsoOfKInjectiveModel L J r hr).inv =
      (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).inv ≫
        (RF).map (DerivedCategory.Q.map f) := by
  apply (cancel_mono (F.totalRightDerivedObjIsoOfKInjectiveModel L J r hr).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← F.totalRightDerivedObjIsoOfKInjectiveModel_hom_naturality_unbounded K I L J q hq r hr
    f m hm, Iso.inv_hom_id_assoc]

end CategoryTheory.Functor
