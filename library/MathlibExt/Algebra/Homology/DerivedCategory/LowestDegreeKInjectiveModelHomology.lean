/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.LowestDegreeSingleUnit
public import Mathlib.Algebra.Homology.Embedding.IsSupported
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Lowest-degree homology from an actual K-injective model

An actual K-injective model supported in degrees at least `n` computes the
lowest-degree total right derived homology as `F` of the original homology.
The original complex may have nonzero terms below `n`: only the model must
be strictly bounded there.

For an original complex which is itself strictly bounded, the inverse of
this comparison is the normalized cochain unit. This identifies computations
from different actual models and gives naturality without choosing maps
between those models. The final comparison specializes this construction to
the shifted injective resolutions of single complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe uC vC uD vD wC wD w

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "RF" =>
  (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))

/-- A strictly bounded actual model gives vanishing below its bound after
applying any additive functor and passing to the total right derived functor. -/
lemma isZero_totalRightDerived_homology_of_strict_model
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    (n i : ℤ) (hi : i < n) [I.IsStrictlyGE n] [I.IsKInjective] :
    IsZero ((DerivedCategory.homologyFunctor D i).obj
      (RF.obj (DerivedCategory.Q.obj K))) := by
  let A := F.mapHomologicalComplex (.up ℤ)
  let e := (DerivedCategory.homologyFunctor D i).mapIso
      (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq) ≪≫
    (DerivedCategory.homologyFunctorFactors D i).app (A.obj I)
  letI : (A.obj I).IsStrictlyGE n := by
    dsimp only [A]
    infer_instance
  exact (CochainComplex.isZero_of_isGE (K := A.obj I) n i hi).of_iso e

/-- The total right derived functor on a single complex has no homology below
its support degree. This client uses the actual shifted injective resolution. -/
lemma isZero_totalRightDerived_single_homology_of_lt
    (M : C) (n i : ℤ) (hi : i < n) :
    IsZero ((DerivedCategory.homologyFunctor D i).obj
      (RF.obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C n).obj M)))) := by
  let R := injectiveResolution M
  exact F.isZero_totalRightDerived_homology_of_strict_model
    ((CochainComplex.singleFunctor C n).obj M) (R.shiftedSingleComplex n)
    (R.shiftedSingleMap n) (by infer_instance) n i hi

variable [PreservesFiniteLimits F]

/-- The lowest-degree total right derived homology computed with an actual
strictly bounded K-injective model. No bound on the terms of `K` is required. -/
def lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    (n : ℤ) [I.IsStrictlyGE n] [I.IsKInjective] :
    (DerivedCategory.homologyFunctor D n).obj (RF.obj (DerivedCategory.Q.obj K)) ≅
      F.obj (K.homology n) := by
  letI := hq
  exact (DerivedCategory.homologyFunctor D n).mapIso
      (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq) ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app
      ((F.mapHomologicalComplex (.up ℤ)).obj I) ≪≫
    F.lowestDegreeHomologyIso I n ≪≫
    (F.mapIso (asIso (HomologicalComplex.homologyMap q n))).symm

/-- Naturality for arbitrary original complexes and a commuting map of their
actual strictly bounded K-injective models. -/
@[reassoc]
lemma lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel_naturality
    (K I L J : CochainComplex C ℤ)
    (q : K ⟶ I) (hq : QuasiIso q) (r : L ⟶ J) (hr : QuasiIso r)
    (n : ℤ) [I.IsStrictlyGE n] [I.IsKInjective]
    [J.IsStrictlyGE n] [J.IsKInjective]
    (f : K ⟶ L) (m : I ⟶ J) (hm : q ≫ m = f ≫ r) :
    (DerivedCategory.homologyFunctor D n).map (RF.map (DerivedCategory.Q.map f)) ≫
        (F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel L J r hr n).hom =
      (F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom ≫
        F.map (HomologicalComplex.homologyMap f n) := by
  letI := hq
  letI := hr
  let A := F.mapHomologicalComplex (.up ℤ)
  let H := DerivedCategory.homologyFunctor D n
  let δ := DerivedCategory.homologyFunctorFactors D n
  let c := F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq
  let c' := F.totalRightDerivedObjIsoOfKInjectiveModel L J r hr
  let a := F.lowestDegreeHomologyIso I n
  let b := F.lowestDegreeHomologyIso J n
  let e := F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n
  let e' := F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel L J r hr n
  have hmH := congrArg
    (fun g => (HomologicalComplex.homologyFunctor C (.up ℤ) n).map g) hm
  simp only [Functor.map_comp] at hmH
  have hqr : F.map (inv (HomologicalComplex.homologyMap q n)) ≫
      F.map (HomologicalComplex.homologyMap f n) ≫
      F.map (HomologicalComplex.homologyMap r n) =
      F.map (HomologicalComplex.homologyMap m n) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← hmH]
    simp [Category.assoc]
  have hrr : F.map (inv (HomologicalComplex.homologyMap r n)) ≫
      F.map (HomologicalComplex.homologyMap r n) = 𝟙 _ := by
    rw [← Functor.map_comp]
    simp
  have he' : e'.hom ≫ F.map (HomologicalComplex.homologyMap r n) =
      H.map c'.hom ≫ δ.hom.app (A.obj J) ≫ b.hom := by
    change (H.map c'.hom ≫ δ.hom.app (A.obj J) ≫ b.hom ≫
        F.map (inv (HomologicalComplex.homologyMap r n))) ≫
      F.map (HomologicalComplex.homologyMap r n) = _
    simp only [Category.assoc, hrr, Category.comp_id]
  have he : e.hom ≫ F.map (HomologicalComplex.homologyMap f n) ≫
      F.map (HomologicalComplex.homologyMap r n) =
      H.map c.hom ≫ δ.hom.app (A.obj I) ≫ a.hom ≫
        F.map (HomologicalComplex.homologyMap m n) := by
    change (H.map c.hom ≫ δ.hom.app (A.obj I) ≫ a.hom ≫
        F.map (inv (HomologicalComplex.homologyMap q n))) ≫
      F.map (HomologicalComplex.homologyMap f n) ≫
      F.map (HomologicalComplex.homologyMap r n) = _
    simpa only [Category.assoc] using congrArg
      (fun g => H.map c.hom ≫ δ.hom.app (A.obj I) ≫ a.hom ≫ g) hqr
  have hc := F.totalRightDerivedObjIsoOfKInjectiveModel_hom_naturality_unbounded
    K I L J q hq r hr f m hm
  have hcH := congrArg (fun g => H.map g) hc
  simp only [Functor.map_comp] at hcH
  change H.map (RF.map (DerivedCategory.Q.map f)) ≫ e'.hom =
    e.hom ≫ F.map (HomologicalComplex.homologyMap f n)
  apply (cancel_mono (F.map (HomologicalComplex.homologyMap r n))).1
  calc
    _ = H.map (RF.map (DerivedCategory.Q.map f)) ≫
        (e'.hom ≫ F.map (HomologicalComplex.homologyMap r n)) := by
      simp only [Category.assoc]
    _ = H.map (RF.map (DerivedCategory.Q.map f)) ≫
        H.map c'.hom ≫ δ.hom.app (A.obj J) ≫ b.hom := by rw [he']
    _ = H.map c.hom ≫ H.map (DerivedCategory.Q.map (A.map m)) ≫
        δ.hom.app (A.obj J) ≫ b.hom := by
      simpa only [Category.assoc] using congrArg
        (fun g => g ≫ δ.hom.app (A.obj J) ≫ b.hom) hcH.symm
    _ = H.map c.hom ≫ δ.hom.app (A.obj I) ≫
        HomologicalComplex.homologyMap (A.map m) n ≫ b.hom := by
      rw [DerivedCategory.homologyFunctorFactors_hom_naturality]
    _ = H.map c.hom ≫ δ.hom.app (A.obj I) ≫ a.hom ≫
        F.map (HomologicalComplex.homologyMap m n) := by
      rw [F.lowestDegreeHomologyIso_naturality n m]
    _ = _ := by simpa only [Category.assoc] using he.symm

/-- The cochain unit normalized using preservation of lowest-degree homology
for a strictly bounded original complex. -/
def lowestDegreeTotalRightDerivedUnit
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    F.obj (K.homology n) ⟶
      (DerivedCategory.homologyFunctor D n).obj (RF.obj (DerivedCategory.Q.obj K)) :=
  (F.lowestDegreeHomologyIso K n).inv ≫
    (DerivedCategory.homologyFunctorFactors D n).inv.app
      ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
    (DerivedCategory.homologyFunctor D n).map (F.totalRightDerivedCochainUnit.app K)

@[reassoc]
lemma lowestDegreeTotalRightDerivedUnit_naturality
    {K L : CochainComplex C ℤ} (n : ℤ) [K.IsStrictlyGE n] [L.IsStrictlyGE n]
    (f : K ⟶ L) :
    F.map (HomologicalComplex.homologyMap f n) ≫
        F.lowestDegreeTotalRightDerivedUnit L n =
      F.lowestDegreeTotalRightDerivedUnit K n ≫
        (DerivedCategory.homologyFunctor D n).map (RF.map (DerivedCategory.Q.map f)) := by
  let A := F.mapHomologicalComplex (.up ℤ)
  let H := DerivedCategory.homologyFunctor D n
  let δ := DerivedCategory.homologyFunctorFactors D n
  let a := F.lowestDegreeHomologyIso K n
  let b := F.lowestDegreeHomologyIso L n
  have h₀ := F.lowestDegreeHomologyIso_inv_naturality n f
  have h₁ := δ.inv.naturality (A.map f)
  simp only [Functor.comp_map] at h₁
  have h₂ := congrArg (fun g => H.map g) (F.totalRightDerivedCochainUnit.naturality f)
  simp only [Functor.map_comp] at h₂
  calc
    _ = (F.map (HomologicalComplex.homologyMap f n) ≫ b.inv) ≫
        δ.inv.app (A.obj L) ≫ H.map (F.totalRightDerivedCochainUnit.app L) := by
      simp only [lowestDegreeTotalRightDerivedUnit, Category.assoc]
    _ = (a.inv ≫ HomologicalComplex.homologyMap (A.map f) n) ≫
        δ.inv.app (A.obj L) ≫ H.map (F.totalRightDerivedCochainUnit.app L) := by rw [h₀]
    _ = a.inv ≫ (δ.inv.app (A.obj K) ≫ H.map (DerivedCategory.Q.map (A.map f))) ≫
        H.map (F.totalRightDerivedCochainUnit.app L) := by
      simpa only [Category.assoc] using congrArg
        (fun g => a.inv ≫ g ≫ H.map (F.totalRightDerivedCochainUnit.app L)) h₁
    _ = a.inv ≫ δ.inv.app (A.obj K) ≫
        (H.map (F.totalRightDerivedCochainUnit.app K) ≫
          H.map (RF.map (DerivedCategory.Q.map f))) := by
      simpa only [Category.assoc] using congrArg
        (fun g => a.inv ≫ δ.inv.app (A.obj K) ≫ g) h₂
    _ = _ := by simp only [lowestDegreeTotalRightDerivedUnit, Category.assoc]

/-- The normalized unit is characterized by the actual model augmentation. -/
@[reassoc]
lemma lowestDegreeTotalRightDerivedUnit_model
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    (n : ℤ) [K.IsStrictlyGE n] [I.IsStrictlyGE n] [I.IsKInjective] :
    F.lowestDegreeTotalRightDerivedUnit K n ≫
      (DerivedCategory.homologyFunctor D n).map
        (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom ≫
      (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj I) ≫
      (F.lowestDegreeHomologyIso I n).hom =
    F.map (HomologicalComplex.homologyMap q n) := by
  let A := F.mapHomologicalComplex (.up ℤ)
  let H := DerivedCategory.homologyFunctor D n
  let δ := DerivedCategory.homologyFunctorFactors D n
  let c := F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq
  let a := F.lowestDegreeHomologyIso K n
  let b := F.lowestDegreeHomologyIso I n
  calc
    _ = a.inv ≫ δ.inv.app (A.obj K) ≫
        H.map (F.totalRightDerivedCochainUnit.app K ≫ c.hom) ≫
        δ.hom.app (A.obj I) ≫ b.hom := by
      simp only [lowestDegreeTotalRightDerivedUnit, Functor.map_comp, Category.assoc]
    _ = a.inv ≫ δ.inv.app (A.obj K) ≫ H.map (DerivedCategory.Q.map (A.map q)) ≫
        δ.hom.app (A.obj I) ≫ b.hom := by
      rw [F.totalRightDerivedObjIsoOfKInjectiveModel_cochainUnit K I q hq]
    _ = a.inv ≫ δ.inv.app (A.obj K) ≫ δ.hom.app (A.obj K) ≫
        HomologicalComplex.homologyMap (A.map q) n ≫ b.hom := by
      rw [DerivedCategory.homologyFunctorFactors_hom_naturality]
    _ = a.inv ≫ δ.inv.app (A.obj K) ≫ δ.hom.app (A.obj K) ≫ a.hom ≫
        F.map (HomologicalComplex.homologyMap q n) := by
      rw [F.lowestDegreeHomologyIso_naturality n q]
    _ = _ := by simp [Category.assoc]

/-- The inverse of the earned homology comparison is the normalized cochain
unit when the original complex is also strictly bounded. -/
lemma lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel_inv
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q)
    (n : ℤ) [K.IsStrictlyGE n] [I.IsStrictlyGE n] [I.IsKInjective] :
    (F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).inv =
      F.lowestDegreeTotalRightDerivedUnit K n := by
  letI := hq
  let A := F.mapHomologicalComplex (.up ℤ)
  let H := DerivedCategory.homologyFunctor D n
  let δ := DerivedCategory.homologyFunctorFactors D n
  let c := F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq
  let b := F.lowestDegreeHomologyIso I n
  let e := F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n
  change e.inv = F.lowestDegreeTotalRightDerivedUnit K n
  have h : F.lowestDegreeTotalRightDerivedUnit K n ≫ e.hom = 𝟙 _ := by
    change F.lowestDegreeTotalRightDerivedUnit K n ≫
      (H.map c.hom ≫ δ.hom.app (A.obj I) ≫ b.hom ≫
        F.map (inv (HomologicalComplex.homologyMap q n))) = 𝟙 _
    calc
      _ = (F.lowestDegreeTotalRightDerivedUnit K n ≫ H.map c.hom ≫
          δ.hom.app (A.obj I) ≫ b.hom) ≫
          F.map (inv (HomologicalComplex.homologyMap q n)) := by
        simp only [Category.assoc]
      _ = F.map (HomologicalComplex.homologyMap q n) ≫
          F.map (inv (HomologicalComplex.homologyMap q n)) := by
        rw [F.lowestDegreeTotalRightDerivedUnit_model K I q hq n]
      _ = _ := by
        rw [← Functor.map_comp]
        simp
  apply (cancel_mono e.hom).1
  simpa only [Iso.inv_hom_id] using h.symm

/-- Model independence for a strictly bounded original complex. No comparison
map between the actual K-injective models is required. -/
lemma lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel_eq
    (K I J : CochainComplex C ℤ)
    (q : K ⟶ I) (hq : QuasiIso q) (r : K ⟶ J) (hr : QuasiIso r)
    (n : ℤ) [K.IsStrictlyGE n] [I.IsStrictlyGE n] [I.IsKInjective]
    [J.IsStrictlyGE n] [J.IsKInjective] :
    F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n =
      F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel K J r hr n := by
  let e := F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n
  let e' := F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel K J r hr n
  have h := F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel_inv K I q hq n
  have h' := F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel_inv K J r hr n
  apply Iso.ext
  change e.hom = e'.hom
  calc
    _ = e.hom ≫ (e'.inv ≫ e'.hom) := by simp
    _ = e.hom ≫ (e.inv ≫ e'.hom) := by rw [h', ← h]
    _ = _ := by simp [Category.assoc]

/-- For strictly bounded original complexes, coefficient naturality holds for
arbitrary choices of actual models and needs no map between those models. -/
@[reassoc]
lemma lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel_naturality_of_strict_bound
    (K I L J : CochainComplex C ℤ)
    (q : K ⟶ I) (hq : QuasiIso q) (r : L ⟶ J) (hr : QuasiIso r)
    (n : ℤ) [K.IsStrictlyGE n] [L.IsStrictlyGE n]
    [I.IsStrictlyGE n] [I.IsKInjective] [J.IsStrictlyGE n] [J.IsKInjective]
    (f : K ⟶ L) :
    (DerivedCategory.homologyFunctor D n).map (RF.map (DerivedCategory.Q.map f)) ≫
        (F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel L J r hr n).hom =
      (F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom ≫
        F.map (HomologicalComplex.homologyMap f n) := by
  let e := F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n
  let e' := F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel L J r hr n
  have he := F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel_inv K I q hq n
  have he' := F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel_inv L J r hr n
  have h := congrArg (fun g => e.hom ≫ g ≫ e'.hom)
    (F.lowestDegreeTotalRightDerivedUnit_naturality n f)
  rw [← he, ← he'] at h
  simpa [Category.assoc] using h.symm

/-- Specializing the general model comparison to a shifted actual injective
resolution gives the previously computed lowest-degree single-unit inverse. -/
lemma lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel_shiftedSingle
    {M : C} (R : InjectiveResolution M) (n : ℤ) :
    F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel
        ((CochainComplex.singleFunctor C n).obj M) (R.shiftedSingleComplex n)
        (R.shiftedSingleMap n) (by infer_instance) n ≪≫
      F.mapIso ((HomologicalComplex.homologyFunctorSingleIso C (.up ℤ) n).app M) =
    ((F.totalRightDerivedSingleUnitIso n).app M).symm := by
  let K := (CochainComplex.singleFunctor C n).obj M
  let s := (HomologicalComplex.homologyFunctorSingleIso C (.up ℤ) n).app M
  let e := F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel
      K (R.shiftedSingleComplex n) (R.shiftedSingleMap n) (by infer_instance) n ≪≫
    F.mapIso s
  let e' := ((F.totalRightDerivedSingleUnitIso n).app M).symm
  have hi : e.inv = (F.totalRightDerivedSingleUnit n).app M := by
    change (F.mapIso s).inv ≫
      (F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel
        K (R.shiftedSingleComplex n) (R.shiftedSingleMap n) (by infer_instance) n).inv = _
    rw [F.lowestDegreeTotalRightDerivedHomologyIsoOfKInjectiveModel_inv]
    rw [F.totalRightDerivedSingleUnit_app]
    simp [lowestDegreeTotalRightDerivedUnit, lowestDegreeSingleHomologyIso, Category.assoc]
  apply Iso.ext
  change e.hom = e'.hom
  apply (cancel_mono (F.totalRightDerivedSingleUnit n).app M).1
  calc
    _ = e.hom ≫ e.inv := by rw [← hi]
    _ = 𝟙 _ := by simp
    _ = _ := by
      change 𝟙 _ = ((F.totalRightDerivedSingleUnitIso n).app M).inv ≫
        ((F.totalRightDerivedSingleUnitIso n).app M).hom
      simp

end CategoryTheory.Functor
