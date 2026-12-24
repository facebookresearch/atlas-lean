/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticProperSmoothSources
public import MathlibExt.CategoryTheory.NativeRingInverseImages
import Mathlib.CategoryTheory.Functor.Derived.Adjunction

/-!
# Derived adjunction along the inverse-image unit

The adjunction on bounded-below derived categories has the prescribed unit on all cochains
and the prescribed counit on complexes of injectives. The relative scope is retained in the
specialization; the construction only needs the ringed-site assumptions, including exactness.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeIntegralPeriodComparison

open CategoryTheory CategoryTheory.Functor
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages

private def cochainAdjunction {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] {L : A ⥤ B} {R : B ⥤ A}
    [L.Additive] [R.Additive] (a : L ⊣ R) :
    L.mapCochainComplexPlus ⊣ R.mapCochainComplexPlus where
  unit := a.unit.mapCochainComplexPlus
  counit := a.counit.mapCochainComplexPlus
  left_triangle_components K := by
    ext i
    exact a.left_triangle_components (K.obj.X i)
  right_triangle_components K := by
    ext i
    exact a.right_triangle_components (K.obj.X i)

universe v u

open DerivedCategory.Plus CochainComplex.Plus in
attribute [local instance] HasDerivedCategory.standard in
private def normalizedAdjunction {C D : Type u} [Category.{v} C] [Category.{v} D]
    {J : GrothendieckTopology C} {T : GrothendieckTopology D} [UnivLE.{max u v, 1}]
    (G : C ⥤ D) [G.IsContinuous J T] (S : Sheaf J CommRingCat.{1}) (R : Sheaf T CommRingCat.{1})
    (φ : S ⟶ (G.sheafPushforwardContinuous CommRingCat.{1} J T).obj R)
    [(pushforward G S R φ).IsRightAdjoint]
    [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasSheafify T AddCommGrpCat.{1}] [T.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [EnoughInjectives (Modules S)] [EnoughInjectives (Modules R)] [PullbackSourceUnit G S R φ] :
    DerivedAdjunctionSource G S R φ := by
  let L := pullback G S R φ
  let P := pushforward G S R φ
  let a := cochainAdjunction (adjunction G S R φ)
  haveI : IsIso L.rightDerivedFunctorPlusUnit := NatIso.isIso_of_isIso_app _
  let e := (asIso L.rightDerivedFunctorPlusUnit).symm
  letI := isLeftDerivedFunctor_of_inverts (quasiIso (Modules S)) L.rightDerivedFunctorPlus e
  haveI : (L.rightDerivedFunctorPlus ⋙ P.rightDerivedFunctorPlus).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ whiskerRight e.hom P.rightDerivedFunctorPlus)
      (quasiIso (Modules S)) :=
    isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e _)
  have h : (localizerMorphism (Modules R)).Derives
      ((P.mapCochainComplexPlus ⋙ Q) ⋙ L.rightDerivedFunctorPlus) :=
    MorphismProperty.IsInvertedBy.of_comp _ _ (localizerMorphism_derives_mapCochainComplexPlus P) _
  letI := h.isRightDerivedFunctor_of_isIso
    (whiskerRight P.rightDerivedFunctorPlusUnit L.rightDerivedFunctorPlus ≫
      (Functor.associator _ _ _).hom) (by dsimp; infer_instance)
  let d := a.derived (quasiIso (Modules S)) (quasiIso (Modules R)) e.hom
    P.rightDerivedFunctorPlusUnit
  refine ⟨d, ?_, ?_⟩
  · intro K
    have hη := a.derivedη_fac_app (quasiIso (Modules S)) e.hom P.rightDerivedFunctorPlusUnit K
    rw [show e.hom.app K = _ from NatIso.isIso_inv_app L.rightDerivedFunctorPlusUnit K,
      Functor.map_inv, IsIso.comp_inv_eq, Category.assoc] at hη
    exact hη
  · intro I
    let K := (InjectiveObject.ι (Modules R)).mapCochainComplexPlus.obj I
    have hε := a.derivedε_fac_app (quasiIso (Modules R)) e.hom P.rightDerivedFunctorPlusUnit K
    rw [show e.hom.app _ = _ from NatIso.isIso_inv_app L.rightDerivedFunctorPlusUnit
      (P.mapCochainComplexPlus.obj K), ← IsIso.eq_inv_comp, ← Functor.map_inv] at hε
    exact hε

open MathlibExt.AlgebraicGeometry
open AnalyticProperSmoothSources GeneralPadicCoefficientFields AnalyticProEtaleCoefficientSources

variable (p : ℕ) [Fact p.Prime] (K : BaseField p) (B : BaseRealization p K)
  (X Y : Over B.analytic) (f : X ⟶ Y)
  (PX : AnalyticProObjectSites.PointRealization p X.left)
  (PY : AnalyticProObjectSites.PointRealization p Y.left)
  (E : EtaleBaseChangeSource p f.left) (Q : ProBaseChangeSource p f.left E)
  [Q.functor.IsContinuous (proTopology p Y.left PY) (proTopology p X.left PX)]
  [(Q.functor.sheafPushforwardContinuous CommRingCat.{1}
    (proTopology p Y.left PY) (proTopology p X.left PX)).IsRightAdjoint]
  [HasSheafify (proTopology p X.left PX) AddCommGrpCat.{1}]
  [(proTopology p X.left PX).WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasSheafify (proTopology p Y.left PY) AddCommGrpCat.{1}]
  [(proTopology p Y.left PY).WEqualsLocallyBijective AddCommGrpCat.{1}]

/-- The normalized derived adjunction along the unit to an inverse-image ring. -/
public def inverseUnitDerivedAdjunction (h : RelativeScope p B X Y f)
    (S : Sheaf (proTopology p Y.left PY) CommRingCat.{1}) [EnoughInjectives (Modules S)]
    [EnoughInjectives (Modules (inverseRing (J := proTopology p Y.left PY)
      (T := proTopology p X.left PX) Q.functor S))]
    [(pushforward Q.functor S (inverseRing (J := proTopology p Y.left PY)
      (T := proTopology p X.left PX) Q.functor S)
      (inverseUnit (J := proTopology p Y.left PY)
        (T := proTopology p X.left PX) Q.functor S)).IsRightAdjoint]
    [PullbackSourceUnit Q.functor S
      (inverseRing (J := proTopology p Y.left PY) (T := proTopology p X.left PX) Q.functor S)
      (inverseUnit (J := proTopology p Y.left PY) (T := proTopology p X.left PX) Q.functor S)] :
    DerivedAdjunctionSource Q.functor S
      (inverseRing (J := proTopology p Y.left PY) (T := proTopology p X.left PX) Q.functor S)
      (inverseUnit (J := proTopology p Y.left PY) (T := proTopology p X.left PX) Q.functor S) := by
  -- The stated geometric scope is not needed for the categorical construction.
  let _ := h
  exact normalizedAdjunction Q.functor S _ _

end WantedExt.AlgebraicGeometry.RelativeIntegralPeriodComparison
