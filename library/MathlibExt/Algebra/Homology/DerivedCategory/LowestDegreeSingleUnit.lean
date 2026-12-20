/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.ShiftedInjectiveResolutionSingle
public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedKInjectiveModelUnit
public import MathlibExt.Algebra.Homology.LowestDegreeLeftExactHomology
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# The lowest-degree unit on single complexes

For a left exact additive functor `F`, the degree-`n` homology of the total right
 derived functor on the single complex supported in degree `n` recovers `F`.

The inverse is computed using an actual injective resolution, extended by zero
and shifted by `-n`. Its construction uses the native K-injective model
comparison and the lowest-degree homology isomorphism for left exact functors.
The two inverse identities identify this computation with the homology of the
cochain unit. Coefficient naturality and independence of the injective
resolution follow without specifying comparison maps between the resolutions.

The resulting natural isomorphism transfers preservation of finite limits to
the degree-`n` derived homology of the single-complex functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe uC vC uD vD wC wD w

namespace CategoryTheory.Functor

section ResolutionHomology

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- Applying a left exact functor to the actual shifted augmentation preserves
its homology isomorphism in the first supported degree. -/
instance isIso_map_shiftedSingleMap_homology {M : C}
    (R : InjectiveResolution M) (n : ℤ) :
    IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (.up ℤ)).map (R.shiftedSingleMap n)) n) :=
  F.isIso_lowestDegree_homologyMap n (R.shiftedSingleMap n)

end ResolutionHomology

section Derived

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "RF" =>
  (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))

/-- A coefficient map and a map of actual injective resolutions give the same
map after passage through the shifted derived homology model. This statement
uses additivity alone; left exactness is needed for the unit inverse below. -/
@[reassoc]
lemma totalRightDerivedSingleModelHomology_naturality
    {M N : C} (R : InjectiveResolution M) (S : InjectiveResolution N)
    {f : M ⟶ N} (φ : InjectiveResolution.Hom R S f) (n : ℤ) :
    (DerivedCategory.homologyFunctor D n).map
        (RF.map (DerivedCategory.Q.map ((CochainComplex.singleFunctor C n).map f))) ≫
      (DerivedCategory.homologyFunctor D n).map
        ((F.totalRightDerivedObjIsoOfKInjectiveModel
          ((CochainComplex.singleFunctor C n).obj N)
          (S.shiftedSingleComplex n) (S.shiftedSingleMap n) (by infer_instance)).hom) ≫
      (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj (S.shiftedSingleComplex n)) =
    (DerivedCategory.homologyFunctor D n).map
        ((F.totalRightDerivedObjIsoOfKInjectiveModel
          ((CochainComplex.singleFunctor C n).obj M)
          (R.shiftedSingleComplex n) (R.shiftedSingleMap n) (by infer_instance)).hom) ≫
      (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj (R.shiftedSingleComplex n)) ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (.up ℤ)).map
          ((shiftFunctor (CochainComplex C ℤ) (-n)).map φ.hom')) n := by
  have h := F.totalRightDerivedObjIsoOfKInjectiveModel_hom_naturality_unbounded
    ((CochainComplex.singleFunctor C n).obj M) (R.shiftedSingleComplex n)
    ((CochainComplex.singleFunctor C n).obj N) (S.shiftedSingleComplex n)
    (R.shiftedSingleMap n) (by infer_instance)
    (S.shiftedSingleMap n) (by infer_instance)
    ((CochainComplex.singleFunctor C n).map f)
    ((shiftFunctor (CochainComplex C ℤ) (-n)).map φ.hom')
    (R.shiftedSingleMap_naturality φ n)
  have hh := congrArg (fun g => (DerivedCategory.homologyFunctor D n).map g) h
  simp only [Functor.map_comp] at hh
  calc
    _ = (DerivedCategory.homologyFunctor D n).map
          ((F.totalRightDerivedObjIsoOfKInjectiveModel
            ((CochainComplex.singleFunctor C n).obj M)
            (R.shiftedSingleComplex n) (R.shiftedSingleMap n) (by infer_instance)).hom) ≫
        (DerivedCategory.homologyFunctor D n).map
          (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map
            ((shiftFunctor (CochainComplex C ℤ) (-n)).map φ.hom'))) ≫
        (DerivedCategory.homologyFunctorFactors D n).hom.app
          ((F.mapHomologicalComplex (.up ℤ)).obj (S.shiftedSingleComplex n)) := by
      simpa only [Category.assoc] using congrArg
        (fun g => g ≫ (DerivedCategory.homologyFunctorFactors D n).hom.app
          ((F.mapHomologicalComplex (.up ℤ)).obj (S.shiftedSingleComplex n))) hh.symm
    _ = _ := by
      rw [DerivedCategory.homologyFunctorFactors_hom_naturality]

variable [PreservesFiniteLimits F]

/-- The lowest-degree homology of the cochain unit, with its single-complex
source identified with `F`. -/
def totalRightDerivedSingleUnit (n : ℤ) :
    F ⟶ (CochainComplex.singleFunctor C n) ⋙ DerivedCategory.Q ⋙ RF ⋙
      DerivedCategory.homologyFunctor D n := by
  let e : (CochainComplex.singleFunctor C n) ⋙
      F.mapHomologicalComplex (.up ℤ) ⋙
      HomologicalComplex.homologyFunctor D (.up ℤ) n ≅ F :=
    NatIso.ofComponents (fun M => F.lowestDegreeSingleHomologyIso M n) (by
      intro M N f
      simpa only [Functor.comp_map] using
        F.lowestDegreeSingleHomologyIso_naturality f n)
  exact e.inv ≫
    (isoWhiskerLeft
      ((CochainComplex.singleFunctor C n) ⋙ F.mapHomologicalComplex (.up ℤ))
      (DerivedCategory.homologyFunctorFactors D n)).inv ≫
    whiskerRight (whiskerLeft (CochainComplex.singleFunctor C n)
      F.totalRightDerivedCochainUnit) (DerivedCategory.homologyFunctor D n)

lemma totalRightDerivedSingleUnit_app (M : C) (n : ℤ) :
    (F.totalRightDerivedSingleUnit n).app M =
      (F.lowestDegreeSingleHomologyIso M n).inv ≫
        (DerivedCategory.homologyFunctorFactors D n).inv.app
          ((F.mapHomologicalComplex (.up ℤ)).obj
            ((CochainComplex.singleFunctor C n).obj M)) ≫
        (DerivedCategory.homologyFunctor D n).map
          (F.totalRightDerivedCochainUnit.app
            ((CochainComplex.singleFunctor C n).obj M)) := rfl

/-- The inverse of the lowest-degree single unit, computed through the actual
shifted injective resolution `R`. The invertibility of the mapped augmentation
is earned by `isIso_map_shiftedSingleMap_homology`. -/
def totalRightDerivedSingleUnitInverse {M : C}
    (R : InjectiveResolution M) (n : ℤ) :
    (DerivedCategory.homologyFunctor D n).obj
      (RF.obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C n).obj M))) ⟶
        F.obj M :=
  (DerivedCategory.homologyFunctor D n).map
      ((F.totalRightDerivedObjIsoOfKInjectiveModel
        ((CochainComplex.singleFunctor C n).obj M)
        (R.shiftedSingleComplex n) (R.shiftedSingleMap n) (by infer_instance)).hom) ≫
    (DerivedCategory.homologyFunctorFactors D n).hom.app
      ((F.mapHomologicalComplex (.up ℤ)).obj (R.shiftedSingleComplex n)) ≫
    inv (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (.up ℤ)).map (R.shiftedSingleMap n)) n) ≫
    (F.lowestDegreeSingleHomologyIso M n).hom

/-- The unit agrees with the actual shifted resolution augmentation after
passage through the native derived model and its homology factorization. -/
@[reassoc]
lemma totalRightDerivedSingleUnit_model {M : C}
    (R : InjectiveResolution M) (n : ℤ) :
    (F.totalRightDerivedSingleUnit n).app M ≫
      (DerivedCategory.homologyFunctor D n).map
        ((F.totalRightDerivedObjIsoOfKInjectiveModel
          ((CochainComplex.singleFunctor C n).obj M)
          (R.shiftedSingleComplex n) (R.shiftedSingleMap n) (by infer_instance)).hom) ≫
      (DerivedCategory.homologyFunctorFactors D n).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj (R.shiftedSingleComplex n)) =
    (F.lowestDegreeSingleHomologyIso M n).inv ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (.up ℤ)).map (R.shiftedSingleMap n)) n := by
  let A := F.mapHomologicalComplex (.up ℤ)
  let H := DerivedCategory.homologyFunctor D n
  let K := (CochainComplex.singleFunctor C n).obj M
  let I := R.shiftedSingleComplex n
  let q : K ⟶ I := R.shiftedSingleMap n
  let c := F.totalRightDerivedObjIsoOfKInjectiveModel K I q
    (by dsimp only [q]; infer_instance)
  let δ := DerivedCategory.homologyFunctorFactors D n
  let s := F.lowestDegreeSingleHomologyIso M n
  change (F.totalRightDerivedSingleUnit n).app M ≫ H.map c.hom ≫
      δ.hom.app (A.obj I) = s.inv ≫ HomologicalComplex.homologyMap (A.map q) n
  calc
    _ = s.inv ≫ δ.inv.app (A.obj K) ≫
        H.map (F.totalRightDerivedCochainUnit.app K ≫ c.hom) ≫
        δ.hom.app (A.obj I) := by
      simp only [totalRightDerivedSingleUnit_app, Functor.map_comp, Category.assoc]
    _ = s.inv ≫ δ.inv.app (A.obj K) ≫
        H.map (DerivedCategory.Q.map (A.map q)) ≫ δ.hom.app (A.obj I) := by
      rw [F.totalRightDerivedObjIsoOfKInjectiveModel_cochainUnit K I q
        (by dsimp only [q]; infer_instance)]
    _ = s.inv ≫ δ.inv.app (A.obj K) ≫ δ.hom.app (A.obj K) ≫
        HomologicalComplex.homologyMap (A.map q) n := by
      rw [DerivedCategory.homologyFunctorFactors_hom_naturality]
    _ = _ := by simp [Category.assoc]

/-- The computed shifted-resolution map is a right inverse of the lowest-degree
single unit. -/
@[reassoc (attr := simp)]
lemma totalRightDerivedSingleUnit_comp_inverse {M : C}
    (R : InjectiveResolution M) (n : ℤ) :
    (F.totalRightDerivedSingleUnit n).app M ≫
      F.totalRightDerivedSingleUnitInverse R n = 𝟙 (F.obj M) := by
  let A := F.mapHomologicalComplex (.up ℤ)
  let H := DerivedCategory.homologyFunctor D n
  let K := (CochainComplex.singleFunctor C n).obj M
  let I := R.shiftedSingleComplex n
  let q : K ⟶ I := R.shiftedSingleMap n
  let c := F.totalRightDerivedObjIsoOfKInjectiveModel K I q
    (by dsimp only [q]; infer_instance)
  let δ := DerivedCategory.homologyFunctorFactors D n
  let s := F.lowestDegreeSingleHomologyIso M n
  let p := HomologicalComplex.homologyMap (A.map q) n
  change (F.totalRightDerivedSingleUnit n).app M ≫
      (H.map c.hom ≫ δ.hom.app (A.obj I) ≫ inv p ≫ s.hom) = 𝟙 (F.obj M)
  calc
    _ = ((F.totalRightDerivedSingleUnit n).app M ≫ H.map c.hom ≫
          δ.hom.app (A.obj I)) ≫ inv p ≫ s.hom := by
      simp only [Category.assoc]
    _ = (s.inv ≫ p) ≫ inv p ≫ s.hom := by
      rw [F.totalRightDerivedSingleUnit_model R n]
    _ = _ := by simp [Category.assoc]

/-- The computed shifted-resolution map is also a left inverse. The proof
cancels the earned model comparison, rather than assuming the unit is an
isomorphism. -/
@[reassoc (attr := simp)]
lemma totalRightDerivedSingleUnitInverse_comp_unit {M : C}
    (R : InjectiveResolution M) (n : ℤ) :
    F.totalRightDerivedSingleUnitInverse R n ≫
      (F.totalRightDerivedSingleUnit n).app M = 𝟙 _ := by
  let A := F.mapHomologicalComplex (.up ℤ)
  let H := DerivedCategory.homologyFunctor D n
  let K := (CochainComplex.singleFunctor C n).obj M
  let I := R.shiftedSingleComplex n
  let q : K ⟶ I := R.shiftedSingleMap n
  let c := F.totalRightDerivedObjIsoOfKInjectiveModel K I q
    (by dsimp only [q]; infer_instance)
  let δ := DerivedCategory.homologyFunctorFactors D n
  let s := F.lowestDegreeSingleHomologyIso M n
  let p := HomologicalComplex.homologyMap (A.map q) n
  change (H.map c.hom ≫ δ.hom.app (A.obj I) ≫ inv p ≫ s.hom) ≫
      (F.totalRightDerivedSingleUnit n).app M = 𝟙 _
  apply (cancel_mono (H.map c.hom ≫ δ.hom.app (A.obj I))).1
  calc
    _ = (H.map c.hom ≫ δ.hom.app (A.obj I) ≫ inv p ≫ s.hom) ≫
        ((F.totalRightDerivedSingleUnit n).app M ≫ H.map c.hom ≫
          δ.hom.app (A.obj I)) := by
      simp only [Category.assoc]
    _ = (H.map c.hom ≫ δ.hom.app (A.obj I) ≫ inv p ≫ s.hom) ≫
        (s.inv ≫ p) := by
      rw [F.totalRightDerivedSingleUnit_model R n]
    _ = _ := by simp [Category.assoc]

/-- Computing the inverse with another actual injective resolution gives the
same map, without choosing a comparison between the resolutions. -/
lemma totalRightDerivedSingleUnitInverse_eq {M : C}
    (R S : InjectiveResolution M) (n : ℤ) :
    F.totalRightDerivedSingleUnitInverse R n =
      F.totalRightDerivedSingleUnitInverse S n := by
  calc
    _ = F.totalRightDerivedSingleUnitInverse R n ≫
        ((F.totalRightDerivedSingleUnit n).app M ≫
          F.totalRightDerivedSingleUnitInverse S n) := by
      rw [F.totalRightDerivedSingleUnit_comp_inverse S n, Category.comp_id]
    _ = (F.totalRightDerivedSingleUnitInverse R n ≫
        (F.totalRightDerivedSingleUnit n).app M) ≫
          F.totalRightDerivedSingleUnitInverse S n := by rw [Category.assoc]
    _ = _ := by
      rw [F.totalRightDerivedSingleUnitInverse_comp_unit R n, Category.id_comp]

/-- The computed inverse is natural in coefficients for arbitrary choices of
injective resolutions. Existence or selection of a map between those
resolutions is unnecessary. -/
@[reassoc]
lemma totalRightDerivedSingleUnitInverse_naturality
    {M N : C} (R : InjectiveResolution M) (S : InjectiveResolution N)
    (f : M ⟶ N) (n : ℤ) :
    (DerivedCategory.homologyFunctor D n).map
        (RF.map (DerivedCategory.Q.map ((CochainComplex.singleFunctor C n).map f))) ≫
      F.totalRightDerivedSingleUnitInverse S n =
    F.totalRightDerivedSingleUnitInverse R n ≫ F.map f := by
  let T := (CochainComplex.singleFunctor C n) ⋙ DerivedCategory.Q ⋙ RF ⋙
    DerivedCategory.homologyFunctor D n
  change T.map f ≫ F.totalRightDerivedSingleUnitInverse S n =
    F.totalRightDerivedSingleUnitInverse R n ≫ F.map f
  calc
    _ = (F.totalRightDerivedSingleUnitInverse R n ≫
        (F.totalRightDerivedSingleUnit n).app M) ≫ T.map f ≫
          F.totalRightDerivedSingleUnitInverse S n := by
      rw [F.totalRightDerivedSingleUnitInverse_comp_unit R n, Category.id_comp]
    _ = F.totalRightDerivedSingleUnitInverse R n ≫
        (F.map f ≫ (F.totalRightDerivedSingleUnit n).app N) ≫
          F.totalRightDerivedSingleUnitInverse S n := by
      simpa only [Category.assoc] using congrArg
        (fun g => F.totalRightDerivedSingleUnitInverse R n ≫ g ≫
          F.totalRightDerivedSingleUnitInverse S n)
        ((F.totalRightDerivedSingleUnit n).naturality f).symm
    _ = _ := by
      simp only [Category.assoc, F.totalRightDerivedSingleUnit_comp_inverse S n,
        Category.comp_id]

/-- The native injective-resolution chooser gives a natural isomorphism whose
hom is the degree-`n` single unit. Every actual shifted resolution computes its
inverse by `totalRightDerivedSingleUnitIso_inv_app`. -/
def totalRightDerivedSingleUnitIso (n : ℤ) :
    F ≅ (CochainComplex.singleFunctor C n) ⋙ DerivedCategory.Q ⋙ RF ⋙
      DerivedCategory.homologyFunctor D n :=
  NatIso.ofComponents (fun M =>
    { hom := (F.totalRightDerivedSingleUnit n).app M
      inv := F.totalRightDerivedSingleUnitInverse (injectiveResolution M) n
      hom_inv_id := F.totalRightDerivedSingleUnit_comp_inverse (injectiveResolution M) n
      inv_hom_id := F.totalRightDerivedSingleUnitInverse_comp_unit (injectiveResolution M) n })
    (by
      intro M N f
      exact (F.totalRightDerivedSingleUnit n).naturality f)

@[simp]
lemma totalRightDerivedSingleUnitIso_hom (n : ℤ) :
    (F.totalRightDerivedSingleUnitIso n).hom = F.totalRightDerivedSingleUnit n := by
  ext M
  rfl

/-- The canonical inverse has the explicit formula associated to any actual
injective resolution, rather than only to the chosen resolution. -/
lemma totalRightDerivedSingleUnitIso_inv_app {M : C}
    (R : InjectiveResolution M) (n : ℤ) :
    (F.totalRightDerivedSingleUnitIso n).inv.app M =
      F.totalRightDerivedSingleUnitInverse R n := by
  change F.totalRightDerivedSingleUnitInverse (injectiveResolution M) n =
    F.totalRightDerivedSingleUnitInverse R n
  exact F.totalRightDerivedSingleUnitInverse_eq (injectiveResolution M) R n

instance isIso_totalRightDerivedSingleUnit_app (M : C) (n : ℤ) :
    IsIso ((F.totalRightDerivedSingleUnit n).app M) := by
  change IsIso ((F.totalRightDerivedSingleUnitIso n).app M).hom
  infer_instance

/-- A general client: the degree-`n` homology of the total right derived functor
on single complexes is left exact, because the computed unit identifies it
with the original left exact functor. -/
instance preservesFiniteLimits_totalRightDerivedSingleHomology (n : ℤ) :
    PreservesFiniteLimits
      ((CochainComplex.singleFunctor C n) ⋙ DerivedCategory.Q ⋙ RF ⋙
        DerivedCategory.homologyFunctor D n) :=
  preservesFiniteLimits_of_natIso (F.totalRightDerivedSingleUnitIso n)

end Derived

end CategoryTheory.Functor
