/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.InverseUnitDerivedAdjunction

/-! # The two identity mates for the inverse-image unit -/

open CategoryTheory MathlibExt.AlgebraicGeometry
open AnalyticProperSmoothSources GeneralPadicCoefficientFields AnalyticProEtaleCoefficientSources
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages
open WantedExt.AlgebraicGeometry.RelativeIntegralPeriodComparison

attribute [local instance] HasDerivedCategory.standard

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
  (h : RelativeScope p B X Y f) (S : Sheaf (proTopology p Y.left PY) CommRingCat.{1})
  [EnoughInjectives (Modules S)]
  [EnoughInjectives (Modules (inverseRing (T := proTopology p X.left PX) Q.functor S))]
  [(pushforward Q.functor S _
    (inverseUnit (T := proTopology p X.left PX) Q.functor S)).IsRightAdjoint]
  [PullbackSourceUnit Q.functor S _ (inverseUnit (T := proTopology p X.left PX) Q.functor S)]

example (M : CochainComplex.Plus (Modules S)) :
    let R := inverseRing (T := proTopology p X.left PX) Q.functor S
    let φ := inverseUnit (T := proTopology p X.left PX) Q.functor S
    let A := inverseUnitDerivedAdjunction p K B X Y f PX PY E Q h S
    A.adj.homEquiv (DerivedCategory.Plus.Q.obj M) _ (𝟙 _) =
      DerivedCategory.Plus.Q.map ((adjunction Q.functor S R φ).unit.mapCochainComplexPlus.app M) ≫
      (pushforward Q.functor S R φ).rightDerivedFunctorPlusUnit.app
        ((pullback Q.functor S R φ).mapCochainComplexPlus.obj M) ≫
      (derivedPushforward Q.functor S R φ).map
        ((pullback Q.functor S R φ).rightDerivedFunctorPlusUnit.app M) := by
  intro R φ A
  exact (A.adj.homEquiv_id _).trans (A.unit_source M)

example (I : CochainComplex.Plus (InjectiveObject
    (Modules (inverseRing (T := proTopology p X.left PX) Q.functor S)))) :
    let R := inverseRing (T := proTopology p X.left PX) Q.functor S
    let φ := inverseUnit (T := proTopology p X.left PX) Q.functor S
    let A := inverseUnitDerivedAdjunction p K B X Y f PX PY E Q h S
    let M := (InjectiveObject.ι (Modules R)).mapCochainComplexPlus.obj I
    (A.adj.homEquiv _ (DerivedCategory.Plus.Q.obj M)).symm (𝟙 _) =
      (derivedPullback Q.functor S R φ).map
        (inv ((pushforward Q.functor S R φ).rightDerivedFunctorPlusUnit.app M)) ≫
      pullbackUnitInverse Q.functor S R φ
        ((pushforward Q.functor S R φ).mapCochainComplexPlus.obj M) ≫
      DerivedCategory.Plus.Q.map
        ((adjunction Q.functor S R φ).counit.mapCochainComplexPlus.app M) := by
  intro R φ A M
  exact (A.adj.homEquiv_symm_id _).trans (A.counit_source I)

#print axioms inverseUnitDerivedAdjunction
