/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RelativeIntegralPeriodCoefficientDerivedAdjunction

/-!
# Tests of the relative coefficient adjunction

For every bounded-below coefficient complex on `Y`, the forward Hom equivalence sends the identity
on its derived pullback to the native cochain unit formula. For a bounded-below complex of
injective coefficient modules on `X`, the inverse Hom equivalence sends the identity on its
derived pushforward to the native cochain counit formula.
-/

noncomputable section

open WantedExt.AlgebraicGeometry.RelativeIntegralPeriodComparison (coefficientDerivedAdjunction)
open _root_.CategoryTheory _root_.CategoryTheory.Functor
open MathlibExt.AlgebraicGeometry AnalyticProperSmoothSources GeneralPadicCoefficientFields
open AnalyticProEtaleCoefficientSources AnalyticPeriodPullbackSources
open MathlibExt.AlgebraicGeometry.RelativeIntegralPeriodComparison
open AnalyticDiamondEtaleSites (analyticEtaleTopology)
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.RingedComplexInverseImageSources

attribute [local instance] HasDerivedCategory.standard

variable (p : ℕ) [Fact p.Prime] (K : BaseField p) (B : BaseRealization p K)
  (X Y : Over B.analytic) (f : X ⟶ Y)
  (PX : AnalyticProObjectSites.PointRealization p X.left)
  (PY : AnalyticProObjectSites.PointRealization p Y.left)
  [HasSheafify (proTopology p X.left PX) CommRingCat.{1}]
  [HasSheafify (proTopology p Y.left PY) CommRingCat.{1}]
  [(etaleInclusion p X.left).IsContinuous
    (analyticEtaleTopology p X.left) (proTopology p X.left PX)]
  [(etaleInclusion p Y.left).IsContinuous
    (analyticEtaleTopology p Y.left) (proTopology p Y.left PY)]
  [((etaleInclusion p X.left).sheafPushforwardContinuous CommRingCat.{1}
    (analyticEtaleTopology p X.left) (proTopology p X.left PX)).IsRightAdjoint]
  [((etaleInclusion p Y.left).sheafPushforwardContinuous CommRingCat.{1}
    (analyticEtaleTopology p Y.left) (proTopology p Y.left PY)).IsRightAdjoint]
  (E : EtaleBaseChangeSource p f.left) (Q : ProBaseChangeSource p f.left E)
  [E.functor.IsContinuous (analyticEtaleTopology p Y.left) (analyticEtaleTopology p X.left)]
  [(E.functor.sheafPushforwardContinuous CommRingCat.{1}
    (analyticEtaleTopology p Y.left) (analyticEtaleTopology p X.left)).IsRightAdjoint]
  [Q.functor.IsContinuous (proTopology p Y.left PY) (proTopology p X.left PX)]
  [(Q.functor.sheafPushforwardContinuous CommRingCat.{1}
    (proTopology p Y.left PY) (proTopology p X.left PX)).IsRightAdjoint]
  (N : RingSquare (J₁ := analyticEtaleTopology p Y.left) (T₁ := analyticEtaleTopology p X.left)
    (J₂ := proTopology p Y.left PY) (T₂ := proTopology p X.left PX)
    E.functor Q.functor (etaleInclusion p Y.left) (etaleInclusion p X.left))
  (PS : PointProjectionSource p K B X Y f PX PY E Q N)
  [HasSheafify (proTopology p X.left PX) AddCommGrpCat.{1}]
  [(proTopology p X.left PX).WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasSheafify (proTopology p Y.left PY) AddCommGrpCat.{1}]
  [(proTopology p Y.left PY).WEqualsLocallyBijective AddCommGrpCat.{1}]
  [(pushforward Q.functor (Zhat p Y.left PY) (Zhat p X.left PX)
    (coefficientScalar p K B X Y f PX PY E Q N PS)).IsRightAdjoint]
  [EnoughInjectives (Modules (Zhat p X.left PX))] [EnoughInjectives (Modules (Zhat p Y.left PY))]

variable (h : RelativeScope p B X Y f)
  [PullbackSourceUnit Q.functor (Zhat p Y.left PY) (Zhat p X.left PX)
    (coefficientScalar p K B X Y f PX PY E Q N PS)]

example (M : CochainComplex.Plus (Modules (Zhat p Y.left PY))) :
    let φ := coefficientScalar p K B X Y f PX PY E Q N PS
    let F := pullback Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
    let G := pushforward Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
    letI _addF : F.Additive :=
      pullback_additive Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
    letI _addG : G.Additive :=
      pushforward_additive Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
    let a := adjunction Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
    let A := coefficientDerivedAdjunction p K B X Y f PX PY E Q N PS h
    (A.adj.homEquiv (DerivedCategory.Plus.Q.obj M) _) (𝟙 _) =
      DerivedCategory.Plus.Q.map (a.unit.mapCochainComplexPlus.app M) ≫
        G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj M) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app M) := by
  dsimp only
  rw [Adjunction.homEquiv_id]
  exact (coefficientDerivedAdjunction p K B X Y f PX PY E Q N PS h).unit_source M

example (I : CochainComplex.Plus (InjectiveObject (Modules (Zhat p X.left PX)))) :
    let φ := coefficientScalar p K B X Y f PX PY E Q N PS
    let G := pushforward Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
    let F := pullback Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
    let F' := derivedPullback Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
    letI _addF : F.Additive :=
      pullback_additive Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
    letI _addG : G.Additive :=
      pushforward_additive Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
    let a := adjunction Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
    let M := (InjectiveObject.ι (Modules (Zhat p X.left PX))).mapCochainComplexPlus.obj I
    let A := coefficientDerivedAdjunction p K B X Y f PX PY E Q N PS h
    (A.adj.homEquiv _ (DerivedCategory.Plus.Q.obj M)).symm (𝟙 _) =
      F'.map (inv (G.rightDerivedFunctorPlusUnit.app M)) ≫
        pullbackUnitInverse Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
          (G.mapCochainComplexPlus.obj M) ≫ DerivedCategory.Plus.Q.map
            (a.counit.mapCochainComplexPlus.app M) := by
  dsimp only
  rw [Adjunction.homEquiv_symm_id]
  exact (coefficientDerivedAdjunction p K B X Y f PX PY E Q N PS h).counit_source I
