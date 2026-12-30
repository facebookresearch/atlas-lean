/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeGaussManinSources
import MathlibExt.CategoryTheory.SheafModuleScalarRestriction

/-! # Scalar restriction for the relative Gauss–Manin connection -/

namespace WantedExt.AlgebraicGeometry.RelativeGaussManinSources

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.AlgebraicGeometry MathlibExt.CategoryTheory
open AnalyticProperSmoothSources GeneralPadicCoefficientFields
open AnalyticDiamondEtaleSites AnalyticProEtaleCoefficientSources
open QualifiedStructuralPeriodSites AnalyticCoefficientPeriodScalars
open NativeRingInverseImages RingedDerivedCoefficientOperations
open NativeRestrictionCohomologyMaps RelativeDeRhamHigherSources
open MathlibExt.AlgebraicGeometry.RelativeGaussManinSources

variable (p : ℕ) [Fact p.Prime] (K : BaseField p) (B : BaseRealization p K)
  (X Y : Over B.analytic) (f : X ⟶ Y)
  (PX : AnalyticProObjectSites.PointRealization p X.left)
  (PY : AnalyticProObjectSites.PointRealization p Y.left)
  [HasSheafify (analyticEtaleTopology p X.left) CommRingCat.{1}]
  [HasSheafify (analyticEtaleTopology p Y.left) CommRingCat.{1}]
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
  [IsIso (constantInverseMap (J := analyticEtaleTopology p X.left) (T := proTopology p X.left PX)
    (etaleInclusion p X.left) (WittVector p (BaseField.residueField p K)))]
  [IsIso (constantInverseMap (J := analyticEtaleTopology p Y.left) (T := proTopology p Y.left PY)
    (etaleInclusion p Y.left) (WittVector p (BaseField.residueField p K)))]
  (SX : Source p K B X PX) (SY : Source p K B Y PY)
  (E : EtaleBaseChangeSource p f.left) (Q : ProBaseChangeSource p f.left E)
  [Q.functor.IsContinuous (proTopology p Y.left PY) (proTopology p X.left PX)]
  [(Q.functor.sheafPushforwardContinuous CommRingCat.{1}
    (proTopology p Y.left PY) (proTopology p X.left PX)).IsRightAdjoint]
  (FX : PrimeTiltSource p X.left PX SX.positive)
  (IX : IntegralWittSource p X.left PX SX.positive FX)
  [HasSheafify (proTopology p X.left PX) AddCommGrpCat.{1}]
  [(proTopology p X.left PX).WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasSheafify (proTopology p Y.left PY) AddCommGrpCat.{1}]
  [(proTopology p Y.left PY).WEqualsLocallyBijective AddCommGrpCat.{1}]
  [∀ U : AnalyticProObjectSites.Etale p X.left,
    (Over.forget U).IsContinuous ((analyticEtaleTopology p X.left).over U)
      (analyticEtaleTopology p X.left)]
  [∀ U : AnalyticProObjectSites.Etale p X.left,
    HasSheafify ((analyticEtaleTopology p X.left).over U) (ModuleCat.{1} ℤ_[p])]
  [((etaleInclusion p X.left).sheafPushforwardContinuous (ModuleCat.{1} ℤ_[p])
    (analyticEtaleTopology p X.left) (proTopology p X.left PX)).IsRightAdjoint]
  [Abelian (ProEtaleIntegralTowers.ProCoefficients p X.left PX)]
  [EnoughInjectives (ℕᵒᵖ ⥤ ProEtaleIntegralTowers.ProCoefficients p X.left PX)]
  [HasLimitsOfShape (Discrete ℕ) (ProEtaleIntegralTowers.ProCoefficients p X.left PX)]
  (T : ProEtaleIntegralTowers.LisseIntegralTower p X.left)
  (TQ : ResolvedFiniteInverseImages.Qualification
    (ProEtaleIntegralTowers.finiteInverseImage p X.left PX) T.tower)
  (L : ProEtaleIntegralTowers.IntegralRealizationSource p X.left PX T TQ)
  [(modulePushforward (etaleInclusion p X.left) (regularEtale p X.left SX.regularSheaf)
    SX.regular (ProEtaleDeRhamSources.originalUnit p K B X PX SX)).IsRightAdjoint]
  (Ω : AnalyticRelativeDeRhamSources.DifferentialSource p f.left SX.regularSheaf)
  (M : AnalyticRelativeDeRhamSources.BaseCoefficientInput p f.left SX.regularSheaf Ω)
  [(modulePushforward (etaleInclusion p Y.left) (regularEtale p Y.left SY.regularSheaf)
    SY.regular (AnalyticPerfectoidPeriodCharts.originalRingUnit p K B Y PY SY)).IsRightAdjoint]
  [IsIso (constantInverseMap (J := analyticEtaleTopology p X.left) (T := proTopology p X.left PX)
    (etaleInclusion p X.left) (BaseField.carrier p K))]
  [IsIso (constantInverseMap (J := analyticEtaleTopology p Y.left) (T := proTopology p Y.left PY)
    (etaleInclusion p Y.left) (BaseField.carrier p K))]
  [EnoughInjectives (Modules (ProEtaleDeRhamSources.relativeRing p K B X Y f PX PY SY E Q))]
  (H : BaseData p K B X Y f PX PY SX SY FX IX T TQ L Ω M)
  [IsIso (constantInverseMap (J := proTopology p Y.left PY) (T := proTopology p X.left PX)
    Q.functor (BaseField.carrier p K))]
  [(NativeRestrictionCohomologyMaps.restrictX (AnalyticAbsoluteDeRhamSources.constantK p K B X PX)
    (ProEtaleDeRhamSources.relativeRing p K B X Y f PX PY SY E Q)
    (ax (E := E) (Q := Q) (H := H))).Additive]

-- Keep the named geometric hypothesis of the interface; scalar restriction is exact on any site
-- with the stated sheafification and injective hypotheses.
set_option linter.unusedVariables false in
/-- Restriction of scalars of modules from the inverse image of `O_Y` to the constant field `K` is
exact. -/
public theorem originalRestrictionExact (h : RelativeScope p B X Y f) :
    ExactCochainUnit (NativeRestrictionCohomologyMaps.restrictX
      (AnalyticAbsoluteDeRhamSources.constantK p K B X PX)
      (ProEtaleDeRhamSources.relativeRing p K B X Y f PX PY SY E Q)
      (ax (E := E) (Q := Q) (H := H))) := by
  exact SheafModuleScalarRestriction.exactCochainUnitRestrictScalars _

end WantedExt.AlgebraicGeometry.RelativeGaussManinSources
