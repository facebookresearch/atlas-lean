/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionMaps

/-!
# Bijectivity of the generic period map

For a prime $p$ and a pole chart and period chart with a `PeriodBridge`, the bridge identifies
the completed rings and sends the formal Cartier parameter to a unit times the period parameter.
Inverting these parameters gives an isomorphism whose underlying map is `genericPeriodMap`.
This is the localization step given the positive period comparison; it does not construct the
bridge or prove a Hecke-stack equivalence.

## References

* Laurent Fargues and Peter Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459v4 (2024), §VI.1, p. 192, for completion along the divisor and inversion of its
  ideal to obtain the generic period ring. https://arxiv.org/abs/2102.13459v4
-/

namespace WantedExt.AlgebraicGeometry.MeromorphicPeriodPositions

open _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry
open LocalWittCoefficientFields RelativeFarguesFontaineRings MarkedUntiltingPeriodModels
open LocalCoefficientScalarFrames AnalyticTateAdicModels
open AnalyticGroupTorsorSites AnalyticBundleModifications AnalyticMeromorphicCoordinates
open MeromorphicHeckeModels MeromorphicPeriodPositionMaps

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (K : CoefficientData p E)
  (R : AffineRealization p) (I : IntegerPresentation p K)
  (A : RelativeFFCurveFamilies.Family p K I) {S : Base p K}
  (T : Untilting p K S) (D : UntiltingCartierModels.Divisor p K R I A T)
  (V : UntiltingCartierChartModels.PeriodChart p K R I A T D)
  {X Z : ESpace p E.field} (d : Z ⟶ X) (U : Puncture p E.field d)
  (Q : PoleChart p E.field d U)
  (B : PeriodBridge p K R I A T D V d U Q)

/-- Bijectivity concerns the same actual parameter-unit normalized localization map. -/
public theorem genericPeriodMap_bijective :
    Function.Bijective (genericPeriodMap p K R I A T D V d U Q B) := by
  let t := formalParameter p E.field d U Q
  let s := V.parameter.value
  let e := positivePeriod p K R I A T D V d U Q B.toCompletionDictionary
  have h : Associated s (e t) := by
    rw [show e t = B.parameterUnit.val * s from B.parameter]
    exact associated_unit_mul_right _ _ B.parameterUnit.isUnit
  let : IsLocalization.Away (e t) (Localization.Away s) :=
    IsLocalization.Away.of_associated h
  have hp : (Submonoid.powers t).map e.toMonoidHom = Submonoid.powers (e t) :=
    Submonoid.map_powers _ _
  let eAway := IsLocalization.ringEquivOfRingEquiv
    (Localization.Away t) (Localization.Away s) e hp
  have hmap : genericPeriodMap p K R I A T D V d U Q B = eAway.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    apply RingHom.ext
    intro a
    exact (genericPeriodMap_coefficients p K R I A T D V d U Q B a).trans
      (IsLocalization.ringEquivOfRingEquiv_eq hp a).symm
  rw [hmap]
  exact eAway.bijective

end WantedExt.AlgebraicGeometry.MeromorphicPeriodPositions
