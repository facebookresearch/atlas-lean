/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import MathlibExt.AlgebraicGeometry.RelativeIntegralPeriodComparison
public import MathlibExt.CategoryTheory.BoundedBelowCochainFunctors

/-!
# Derived adjunction for relative integral coefficients

For a proper smooth relative map `f : X ⟶ Y`, consider the bounded-below derived categories of
`Ẑ_p`-modules on the pro-étale sites of `X` and `Y`. Assume both module categories have enough
injectives and the coefficient pullback comparison is invertible on every bounded-below cochain
complex (`PullbackSourceUnit`). Its inverse exhibits derived pullback as a left derived functor.
For pushforward the comparison need only be invertible on complexes of injectives. The derived
unit recovers the native cochain formula on every bounded-below complex on `Y`; the counit
recovers its formula on bounded-below complexes of injectives on `X`.

## References

* [The Mathlib Community, *Mathlib* (`Adjunction.derived`, v4.36.0)][mathlib-v4-36-0]
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeIntegralPeriodComparison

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

set_option linter.unusedVariables false in
/-- The normalized derived adjunction of `Ẑ_p`-modules along the relative pro-étale map. -/
@[nolint unusedArguments]
public def coefficientDerivedAdjunction (h : RelativeScope p B X Y f)
    [PullbackSourceUnit Q.functor (Zhat p Y.left PY) (Zhat p X.left PX)
      (coefficientScalar p K B X Y f PX PY E Q N PS)] :
    DerivedAdjunctionSource Q.functor (Zhat p Y.left PY) (Zhat p X.left PX)
      (coefficientScalar p K B X Y f PX PY E Q N PS) := by
  let φ := coefficientScalar p K B X Y f PX PY E Q N PS
  let F := pullback Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
  let G := pushforward Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
  haveI addF : F.Additive := pullback_additive Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
  haveI addG : G.Additive := pushforward_additive Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ
  let a := Adjunction.mapCochainComplexPlus (F := F) (G := G)
    (adjunction Q.functor (Zhat p Y.left PY) (Zhat p X.left PX) φ)
  let W := CochainComplex.Plus.quasiIso (Modules (Zhat p Y.left PY))
  let V := CochainComplex.Plus.quasiIso (Modules (Zhat p X.left PX))
  haveI isoApp (M : CochainComplex.Plus (Modules (Zhat p Y.left PY))) :
      IsIso (F.rightDerivedFunctorPlusUnit.app M) :=
    PullbackSourceUnit.unitIso (G := Q.functor) (S := Zhat p Y.left PY) (R := Zhat p X.left PX)
      (φ := coefficientScalar p K B X Y f PX PY E Q N PS) M
  haveI hF : IsIso F.rightDerivedFunctorPlusUnit := NatIso.isIso_of_isIso_app _
  let α := (asIso F.rightDerivedFunctorPlusUnit).inv
  let β := G.rightDerivedFunctorPlusUnit
  haveI leftDerived : F.rightDerivedFunctorPlus.IsLeftDerivedFunctor α W :=
    isLeftDerivedFunctor_of_inverts W _ (asIso F.rightDerivedFunctorPlusUnit).symm
  haveI leftComp : (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ whiskerRight α G.rightDerivedFunctorPlus) W :=
    isLeftDerivedFunctor_of_inverts W _ (asIso _)
  haveI rightComp := G.isRightDerivedFunctor_rightDerivedFunctorPlus_comp F.rightDerivedFunctorPlus
  let A := a.derived W V (G' := F.rightDerivedFunctorPlus) (F' := G.rightDerivedFunctorPlus) α β
  refine ⟨A, ?_, ?_⟩
  · intro M
    change A.unit.app (DerivedCategory.Plus.Q.obj M) = DerivedCategory.Plus.Q.map (a.unit.app M) ≫
      β.app (F.mapCochainComplexPlus.obj M) ≫ G.rightDerivedFunctorPlus.map
        (F.rightDerivedFunctorPlusUnit.app M)
    simpa only [A, Adjunction.derived_unit, α, asIso_inv, NatIso.isIso_inv_app, Functor.map_inv,
      IsIso.comp_inv_eq, Category.assoc] using a.derivedη_fac_app W α β M
  · intro I
    let M := (InjectiveObject.ι (Modules (Zhat p X.left PX))).mapCochainComplexPlus.obj I
    change A.counit.app (DerivedCategory.Plus.Q.obj M) =
      F.rightDerivedFunctorPlus.map (inv (β.app M)) ≫
        inv (F.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj M)) ≫
        DerivedCategory.Plus.Q.map (a.counit.app M)
    simpa only [A, Adjunction.derived_counit, α, asIso_inv, NatIso.isIso_inv_app,
      Functor.map_inv, IsIso.eq_inv_comp] using a.derivedε_fac_app V α β M

end WantedExt.AlgebraicGeometry.RelativeIntegralPeriodComparison
