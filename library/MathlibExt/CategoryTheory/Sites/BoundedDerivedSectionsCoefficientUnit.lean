/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.BoundedTotalDerivedSections
public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedCoefficientUnit

/-!
# Canonical coefficient units for bounded derived sections

The bounded termwise-to-total sections map is the actual canonical cochain unit.
This identifies its coefficient squares and their homology maps with the native
total derived coefficient construction. A quasi-isomorphism to a K-injective
complex supplies the actual computing chart for the same bounded unit.

The original small-site hypotheses provide sheafification, global sections and
the Grothendieck abelian sheaf category. No agreement between the two units or
between a desired computing model and the derived object is assumed.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SmallSiteDerivedSections

open Limits

universe uC vC uA vA wS wA

variable {C : Type uC} [Category.{vC} C] (J : GrothendieckTopology C)
  (A : Type uA) [Category.{vA} A] [Abelian A]
  [EssentiallySmall.{vA} C] [IsGrothendieckAbelian.{vA} A]
  [HasSheafify ((equivSmallModel.{vA} C).inverse.inducedTopology J) A]
  [HasDerivedCategory.{wS} (Sheaf J A)] [HasDerivedCategory.{wA} A]

/-- The existing bounded sections unit is the actual canonical cochain unit. -/
theorem termwiseToTotal_eq_canonical_cochainUnit
    (K : CochainComplex.Plus (Sheaf J A)) :
    (termwiseToTotal J A).app K =
      (globalSections J A).totalRightDerivedCochainUnit.app K.obj := by
  rw [termwiseToTotal_cochain_unit, Functor.totalRightDerivedCochainUnit_app]

/-- Coefficients commute with the original bounded termwise-to-total map. -/
@[reassoc]
theorem termwiseToTotal_coefficient
    (α : globalSections J A ⟶ globalSections J A)
    (K : CochainComplex.Plus (Sheaf J A)) :
    DerivedCategory.Q.map ((α.mapHomologicalComplex (.up ℤ)).app K.obj) ≫
        (termwiseToTotal J A).app K =
      (termwiseToTotal J A).app K ≫
        (Functor.totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K.obj) := by
  rw [termwiseToTotal_eq_canonical_cochainUnit]
  exact Functor.totalRightDerivedCochainUnit_coefficient_naturality_app α K.obj

/-- K-injectivity earns invertibility of the bounded unit at that complex. -/
instance isIso_termwiseToTotal_app_of_isKInjective
    (K : CochainComplex.Plus (Sheaf J A)) [K.obj.IsKInjective] :
    IsIso ((termwiseToTotal J A).app K) := by
  rw [termwiseToTotal_eq_canonical_cochainUnit]
  infer_instance

/-- A genuine K-injective model computes the original bounded sections unit. -/
@[reassoc]
theorem termwiseToTotal_comp_kInjective_model
    (K : CochainComplex.Plus (Sheaf J A)) (I : CochainComplex (Sheaf J A) ℤ)
    (q : K.obj ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    (termwiseToTotal J A).app K ≫
        ((globalSections J A).totalRightDerivedObjIsoOfKInjectiveModel K.obj I q hq).hom =
      DerivedCategory.Q.map
        (((globalSections J A).mapHomologicalComplex (.up ℤ)).map q) := by
  rw [termwiseToTotal_eq_canonical_cochainUnit]
  exact (globalSections J A).totalRightDerivedObjIsoOfKInjectiveModel_cochainUnit
    K.obj I q hq

/-- The same actual chart computes the bounded termwise cohomology unit. -/
@[reassoc]
theorem termwiseCohomologyUnit_comp_kInjective_model
    (K : CochainComplex.Plus (Sheaf J A)) (I : CochainComplex (Sheaf J A) ℤ)
    (q : K.obj ⟶ I) (hq : QuasiIso q) [I.IsKInjective] (n : ℤ) :
    termwiseCohomologyUnit J A K n ≫
        (DerivedCategory.homologyFunctor A n).map
          ((globalSections J A).totalRightDerivedObjIsoOfKInjectiveModel K.obj I q hq).hom =
      (DerivedCategory.homologyFunctorFactors A n).inv.app
          (((globalSections J A).mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
        (DerivedCategory.homologyFunctor A n).map
          (DerivedCategory.Q.map
            (((globalSections J A).mapHomologicalComplex (.up ℤ)).map q)) := by
  let H := DerivedCategory.homologyFunctor A n
  let c := (DerivedCategory.homologyFunctorFactors A n).inv.app
    (((globalSections J A).mapHomologicalComplex (.up ℤ)).obj K.obj)
  let e := (globalSections J A).totalRightDerivedObjIsoOfKInjectiveModel K.obj I q hq
  have hu := termwiseToTotal_comp_kInjective_model J A K I q hq
  change (c ≫ H.map ((termwiseToTotal J A).app K)) ≫ H.map e.hom = _
  calc
    (c ≫ H.map ((termwiseToTotal J A).app K)) ≫ H.map e.hom =
        c ≫ (H.map ((termwiseToTotal J A).app K) ≫ H.map e.hom) := Category.assoc _ _ _
    _ = c ≫ H.map ((termwiseToTotal J A).app K ≫ e.hom) := by rw [H.map_comp]
    _ = _ := by rw [hu]

/-- The bounded cohomology unit retains coefficient naturality in every degree. -/
@[reassoc]
theorem termwiseCohomologyUnit_coefficient
    (α : globalSections J A ⟶ globalSections J A)
    (K : CochainComplex.Plus (Sheaf J A)) (n : ℤ) :
    HomologicalComplex.homologyMap ((α.mapHomologicalComplex (.up ℤ)).app K.obj) n ≫
        termwiseCohomologyUnit J A K n =
      termwiseCohomologyUnit J A K n ≫
        (DerivedCategory.homologyFunctor A n).map
          ((Functor.totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K.obj)) := by
  let H := DerivedCategory.homologyFunctor A n
  let a := (α.mapHomologicalComplex (.up ℤ)).app K.obj
  let c := (DerivedCategory.homologyFunctorFactors A n).inv.app
    (((globalSections J A).mapHomologicalComplex (.up ℤ)).obj K.obj)
  let u := (termwiseToTotal J A).app K
  let δ := (Functor.totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K.obj)
  have hc : HomologicalComplex.homologyMap a n ≫ c =
      c ≫ H.map (DerivedCategory.Q.map a) :=
    (DerivedCategory.homologyFunctorFactors A n).inv.naturality a
  have hu : DerivedCategory.Q.map a ≫ u = u ≫ δ := termwiseToTotal_coefficient J A α K
  change HomologicalComplex.homologyMap a n ≫ (c ≫ H.map u) =
    (c ≫ H.map u) ≫ H.map δ
  calc
    HomologicalComplex.homologyMap a n ≫ (c ≫ H.map u) =
        (HomologicalComplex.homologyMap a n ≫ c) ≫ H.map u := (Category.assoc _ _ _).symm
    _ = (c ≫ H.map (DerivedCategory.Q.map a)) ≫ H.map u := by rw [hc]
    _ = c ≫ (H.map (DerivedCategory.Q.map a) ≫ H.map u) := Category.assoc _ _ _
    _ = c ≫ H.map (DerivedCategory.Q.map a ≫ u) := by rw [H.map_comp]
    _ = c ≫ H.map (u ≫ δ) := by rw [hu]
    _ = c ≫ (H.map u ≫ H.map δ) := by rw [H.map_comp]
    _ = (c ≫ H.map u) ≫ H.map δ := (Category.assoc _ _ _).symm

/-- Coefficients and the canonical model compute the same original bounded unit. -/
@[reassoc]
theorem termwiseToTotal_coefficient_kInjective_model
    (α : globalSections J A ⟶ globalSections J A)
    (K : CochainComplex.Plus (Sheaf J A)) (I : CochainComplex (Sheaf J A) ℤ)
    (q : K.obj ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    DerivedCategory.Q.map ((α.mapHomologicalComplex (.up ℤ)).app K.obj) ≫
        (termwiseToTotal J A).app K ≫
          ((globalSections J A).totalRightDerivedObjIsoOfKInjectiveModel K.obj I q hq).hom =
      (termwiseToTotal J A).app K ≫
        ((globalSections J A).totalRightDerivedObjIsoOfKInjectiveModel K.obj I q hq).hom ≫
          DerivedCategory.Q.map ((α.mapHomologicalComplex (.up ℤ)).app I) := by
  rw [termwiseToTotal_eq_canonical_cochainUnit]
  exact Functor.totalRightDerivedCochainUnit_coefficient_model α K.obj I q hq

end CategoryTheory.SmallSiteDerivedSections
