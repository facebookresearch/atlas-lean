/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedCohomologyUnit

/-!
# Canonical cohomology maps between genuine computing models

A cochain map and an actual augmentation-compatible map of K-injective models
have the same canonical cohomology map. The computing charts and original
unit maps identify this map without an assumed homology comparison or an
isomorphism hypothesis on the mapped model morphism.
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

/-- Actual model morphisms compute canonical cohomology maps. -/
@[reassoc]
lemma totalRightDerivedHomologyIsoOfKInjectiveModel_hom_naturality
    (K I L J : CochainComplex C ℤ)
    (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective]
    (r : L ⟶ J) (hr : QuasiIso r) [J.IsKInjective]
    (f : K ⟶ L) (m : I ⟶ J) (hm : q ≫ m = f ≫ r) (n : ℤ) :
    (F.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map m) n =
      (DerivedCategory.homologyFunctor D n).map ((RF).map (DerivedCategory.Q.map f)) ≫
        (F.totalRightDerivedHomologyIsoOfKInjectiveModel L J r hr n).hom := by
  rw [totalRightDerivedHomologyIsoOfKInjectiveModel_hom_assoc,
    totalRightDerivedHomologyIsoOfKInjectiveModel_hom,
    ← DerivedCategory.homologyFunctorFactors_hom_naturality, ← Functor.map_comp_assoc,
    F.totalRightDerivedObjIsoOfKInjectiveModel_hom_naturality_unbounded K I L J q hq r hr f m hm,
    Functor.map_comp_assoc]

/-- The inverse charts retain the same actual cochain square. -/
@[reassoc]
lemma totalRightDerivedHomologyIsoOfKInjectiveModel_inv_naturality
    (K I L J : CochainComplex C ℤ)
    (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective]
    (r : L ⟶ J) (hr : QuasiIso r) [J.IsKInjective]
    (f : K ⟶ L) (m : I ⟶ J) (hm : q ≫ m = f ≫ r) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map m) n ≫
      (F.totalRightDerivedHomologyIsoOfKInjectiveModel L J r hr n).inv =
    (F.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).inv ≫
      (DerivedCategory.homologyFunctor D n).map ((RF).map (DerivedCategory.Q.map f)) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact F.totalRightDerivedHomologyIsoOfKInjectiveModel_hom_naturality K I L J q hq r hr f m hm n

/-- The canonical cohomology map is the conjugate of the original mapped
model morphism through the two constructed charts. -/
lemma totalRightDerivedHomologyMap_eq_model_conjugate
    (K I L J : CochainComplex C ℤ)
    (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective]
    (r : L ⟶ J) (hr : QuasiIso r) [J.IsKInjective]
    (f : K ⟶ L) (m : I ⟶ J) (hm : q ≫ m = f ≫ r) (n : ℤ) :
    (DerivedCategory.homologyFunctor D n).map ((RF).map (DerivedCategory.Q.map f)) =
      (F.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map m) n ≫
        (F.totalRightDerivedHomologyIsoOfKInjectiveModel L J r hr n).inv := by
  have h := congrArg
    (fun g => g ≫ (F.totalRightDerivedHomologyIsoOfKInjectiveModel L J r hr n).inv)
    (F.totalRightDerivedHomologyIsoOfKInjectiveModel_hom_naturality
      K I L J q hq r hr f m hm n)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h.symm

/-- The original canonical unit and the two actual model readings form the
same cochain-map square. -/
@[reassoc]
lemma totalRightDerivedCohomologyUnit_model_naturality
    (K I L J : CochainComplex C ℤ)
    (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective]
    (r : L ⟶ J) (hr : QuasiIso r) [J.IsKInjective]
    (f : K ⟶ L) (m : I ⟶ J) (hm : q ≫ m = f ≫ r) (n : ℤ) :
    F.totalRightDerivedCohomologyUnit K n ≫
        (F.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map m) n =
      HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n ≫
        F.totalRightDerivedCohomologyUnit L n ≫
          (F.totalRightDerivedHomologyIsoOfKInjectiveModel L J r hr n).hom := by
  rw [F.totalRightDerivedHomologyIsoOfKInjectiveModel_hom_naturality
      K I L J q hq r hr f m hm n,
    ← Category.assoc, ← F.totalRightDerivedCohomologyUnit_naturality f n, Category.assoc]

end CategoryTheory.Functor
