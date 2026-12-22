/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedCoefficientUnit
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Cohomology of the canonical total derived unit

The canonical K-injective computing isomorphism induces a cohomology chart.
The original cochain unit, followed by this chart, is the homology map of the
actual quasi-isomorphism to the computing model. Coefficient transformations
and cochain maps commute with these original maps.

These statements construct their charts from the canonical derived object.
Neither a desired cohomology comparison nor agreement with the unit is an
additional hypothesis.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC vC uD vD wC wD w

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

set_option quotPrecheck false in
local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- The actual canonical model chart, read by the native homology functor. -/
def totalRightDerivedHomologyIsoOfKInjectiveModel
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] (n : ℤ) :
    (DerivedCategory.homologyFunctor D n).obj ((RF).obj (DerivedCategory.Q.obj K)) ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n :=
  (DerivedCategory.homologyFunctor D n).mapIso
      (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq) ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)

@[reassoc]
lemma totalRightDerivedHomologyIsoOfKInjectiveModel_hom
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] (n : ℤ) :
    (F.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom =
      (DerivedCategory.homologyFunctor D n).map
          (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom ≫
        (DerivedCategory.homologyFunctorFactors D n).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) := rfl

@[reassoc]
lemma totalRightDerivedHomologyIsoOfKInjectiveModel_inv
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] (n : ℤ) :
    (F.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).inv =
      (DerivedCategory.homologyFunctorFactors D n).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
        (DerivedCategory.homologyFunctor D n).map
          (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).inv := rfl

/-- The cochain unit with its original source homology normalized by the native
quotient-to-homology factorization. -/
def totalRightDerivedCohomologyUnit (K : CochainComplex C ℤ) (n : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology n ⟶
      (DerivedCategory.homologyFunctor D n).obj ((RF).obj (DerivedCategory.Q.obj K)) :=
  (DerivedCategory.homologyFunctorFactors D n).inv.app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
    (DerivedCategory.homologyFunctor D n).map (F.totalRightDerivedCochainUnit.app K)

/-- Normalized cohomology units retain naturality in the original cochain map. -/
@[reassoc]
lemma totalRightDerivedCohomologyUnit_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n ≫
      F.totalRightDerivedCohomologyUnit L n =
    F.totalRightDerivedCohomologyUnit K n ≫
      (DerivedCategory.homologyFunctor D n).map ((RF).map (DerivedCategory.Q.map f)) := by
  let H := DerivedCategory.homologyFunctor D n
  let a := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map f
  have hc : HomologicalComplex.homologyMap a n ≫
      (DerivedCategory.homologyFunctorFactors D n).inv.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) =
    (DerivedCategory.homologyFunctorFactors D n).inv.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      H.map (DerivedCategory.Q.map a) :=
    (DerivedCategory.homologyFunctorFactors D n).inv.naturality a
  have hu := F.totalRightDerivedCochainUnit_naturality f
  change HomologicalComplex.homologyMap a n ≫
      ((DerivedCategory.homologyFunctorFactors D n).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) ≫
        H.map (F.totalRightDerivedCochainUnit.app L)) =
    ((DerivedCategory.homologyFunctorFactors D n).inv.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      H.map (F.totalRightDerivedCochainUnit.app K)) ≫ H.map ((RF).map (DerivedCategory.Q.map f))
  rw [← Category.assoc, hc, Category.assoc, ← H.map_comp, hu, H.map_comp]
  simp only [Category.assoc]

/-- The normalized unit is a natural transformation on all cochain complexes. -/
def totalRightDerivedCohomologyUnitNatTrans (n : ℤ) :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n ⟶
      DerivedCategory.Q ⋙ (RF ⋙ DerivedCategory.homologyFunctor D n) where
  app K := F.totalRightDerivedCohomologyUnit K n
  naturality {X Y} f :=
    F.totalRightDerivedCohomologyUnit_naturality (K := X) (L := Y) f n

@[simp]
lemma totalRightDerivedCohomologyUnitNatTrans_app
    (K : CochainComplex C ℤ) (n : ℤ) :
    (F.totalRightDerivedCohomologyUnitNatTrans n).app K =
      F.totalRightDerivedCohomologyUnit K n := rfl

/-- The original unit followed by the actual model chart is the original
mapped quasi-isomorphism on homology. -/
@[reassoc]
lemma totalRightDerivedCohomologyUnit_comp_model
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] (n : ℤ) :
    F.totalRightDerivedCohomologyUnit K n ≫
        (F.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q) n := by
  let H := DerivedCategory.homologyFunctor D n
  let E := F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq
  let a := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map q
  have hu : H.map (F.totalRightDerivedCochainUnit.app K) ≫ H.map E.hom =
      H.map (DerivedCategory.Q.map a) := by
    have h := congrArg (fun f => H.map f)
      (F.totalRightDerivedObjIsoOfKInjectiveModel_cochainUnit K I q hq)
    simpa only [Functor.map_comp] using h
  have hf : H.map (DerivedCategory.Q.map a) ≫
      (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) =
    (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      HomologicalComplex.homologyMap a n :=
    (DerivedCategory.homologyFunctorFactors D n).hom.naturality a
  have hstep : H.map (F.totalRightDerivedCochainUnit.app K) ≫
      (H.map E.hom ≫ (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) =
    (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      HomologicalComplex.homologyMap a n := by
    rw [← Category.assoc, hu]
    exact hf
  change ((DerivedCategory.homologyFunctorFactors D n).inv.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      H.map (F.totalRightDerivedCochainUnit.app K)) ≫
        (H.map E.hom ≫ (DerivedCategory.homologyFunctorFactors D n).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) =
      HomologicalComplex.homologyMap a n
  rw [Category.assoc, hstep]
  exact Iso.inv_hom_id_assoc
    ((DerivedCategory.homologyFunctorFactors D n).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (HomologicalComplex.homologyMap a n)

section Coefficients

variable {F} {G : C ⥤ D} [G.Additive]

set_option quotPrecheck false in
local notation "RG" =>
  (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- Coefficients commute with the normalized actual cochain unit. -/
@[reassoc]
lemma totalRightDerivedCohomologyUnit_coefficient_naturality_app
    (α : F ⟶ G) (K : CochainComplex C ℤ) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app K) n ≫
      G.totalRightDerivedCohomologyUnit K n =
    F.totalRightDerivedCohomologyUnit K n ≫
      (DerivedCategory.homologyFunctor D n).map
        ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K)) := by
  let H := DerivedCategory.homologyFunctor D n
  let a := (α.mapHomologicalComplex (ComplexShape.up ℤ)).app K
  have hc : HomologicalComplex.homologyMap a n ≫
      (DerivedCategory.homologyFunctorFactors D n).inv.app
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
    (DerivedCategory.homologyFunctorFactors D n).inv.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      H.map (DerivedCategory.Q.map a) :=
    (DerivedCategory.homologyFunctorFactors D n).inv.naturality a
  have hu := totalRightDerivedCochainUnit_coefficient_naturality_app α K
  change HomologicalComplex.homologyMap a n ≫
      ((DerivedCategory.homologyFunctorFactors D n).inv.app
          ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        H.map (G.totalRightDerivedCochainUnit.app K)) =
    ((DerivedCategory.homologyFunctorFactors D n).inv.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      H.map (F.totalRightDerivedCochainUnit.app K)) ≫
        H.map ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K))
  rw [← Category.assoc, hc, Category.assoc, ← H.map_comp, hu, H.map_comp]
  simp only [Category.assoc]

/-- The coefficient square is equality of natural transformations. -/
@[reassoc]
lemma totalRightDerivedCohomologyUnit_coefficient_naturality
    (α : F ⟶ G) (n : ℤ) :
    whiskerRight (α.mapHomologicalComplex (ComplexShape.up ℤ))
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n) ≫
      G.totalRightDerivedCohomologyUnitNatTrans n =
    F.totalRightDerivedCohomologyUnitNatTrans n ≫
      whiskerLeft DerivedCategory.Q
        (whiskerRight (totalRightDerivedCoefficient α) (DerivedCategory.homologyFunctor D n)) := by
  ext K
  change HomologicalComplex.homologyMap
      ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app K) n ≫
        G.totalRightDerivedCohomologyUnit K n =
    F.totalRightDerivedCohomologyUnit K n ≫
      (DerivedCategory.homologyFunctor D n).map
        ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K))
  exact totalRightDerivedCohomologyUnit_coefficient_naturality_app α K n

/-- The cohomology charts compute the canonical coefficient transformation on
one genuine common model. -/
@[reassoc]
lemma totalRightDerivedHomologyIsoOfKInjectiveModel_coefficient
    (α : F ⟶ G) (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] (n : ℤ) :
    (DerivedCategory.homologyFunctor D n).map
        ((totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K)) ≫
      (G.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom =
    (F.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom ≫
      HomologicalComplex.homologyMap
        ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app I) n := by
  let H := DerivedCategory.homologyFunctor D n
  let EF := F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq
  let EG := G.totalRightDerivedObjIsoOfKInjectiveModel K I q hq
  let a := (α.mapHomologicalComplex (ComplexShape.up ℤ)).app I
  let δ := (totalRightDerivedCoefficient α).app (DerivedCategory.Q.obj K)
  have hm : H.map δ ≫ H.map EG.hom =
      H.map EF.hom ≫ H.map (DerivedCategory.Q.map a) := by
    have h := congrArg (fun f => H.map f)
      (totalRightDerivedCoefficient_comp_model_hom α K I q hq)
    simpa only [Functor.map_comp] using h
  have hf : H.map (DerivedCategory.Q.map a) ≫
      (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) =
    (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
      HomologicalComplex.homologyMap a n :=
    (DerivedCategory.homologyFunctorFactors D n).hom.naturality a
  change H.map δ ≫ (H.map EG.hom ≫
      (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) =
    (H.map EF.hom ≫ (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) ≫
      HomologicalComplex.homologyMap a n
  rw [← Category.assoc, hm]
  simp only [Category.assoc]
  rw [hf]

/-- The original coefficient unit and its actual model reading commute in the
same cohomology degree. -/
@[reassoc]
lemma totalRightDerivedCohomologyUnit_coefficient_model
    (α : F ⟶ G) (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    [I.IsKInjective] (n : ℤ) :
    HomologicalComplex.homologyMap
        ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app K) n ≫
      G.totalRightDerivedCohomologyUnit K n ≫
        (G.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom =
    F.totalRightDerivedCohomologyUnit K n ≫
      (F.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom ≫
        HomologicalComplex.homologyMap
          ((α.mapHomologicalComplex (ComplexShape.up ℤ)).app I) n := by
  rw [← Category.assoc, totalRightDerivedCohomologyUnit_coefficient_naturality_app,
    Category.assoc, totalRightDerivedHomologyIsoOfKInjectiveModel_coefficient]

end Coefficients

end CategoryTheory.Functor
