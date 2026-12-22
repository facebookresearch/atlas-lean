/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionMaps
public import MathlibExt.AlgebraicGeometry.ReductiveGroupSchemeModels
public import MathlibExt.AlgebraicGeometry.AnalyticProObjectSites
public import MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionsGenericPeriodMapBijective
public import MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionsLocalPositionIffPeriod
public import MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionsPeriodModuleGeneratorMap
public import MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionFrameIndependence

/-!
# Actual source period bridges and Hecke position comparison requests

The chart constructor starts from the full source marked-untilt cover.
Its bridge uses the actual chart model/global-ring dictionary and every
finite completion stage. The Cartier/period parameter unit is explicit.
Lattice requests concern the actual completed global
comparison, with every representation and every original frame retained.
The local position comparison `localPosition_iff_period` is proved in
`MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionsLocalPositionIffPeriod`.
The period module generator map `periodModule_generator_map` is proved in
`MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionsPeriodModuleGeneratorMap`.
The period bound frame independence `periodBound_frame_independence` is proved in
`MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionsPeriodBoundFrameIndependence`.
Frame independence of the exact positive double coset, `periodPosition_frame_independence`,
is proved in `MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionFrameIndependence`.

Source: Fargues--Scholze, arXiv:2102.13459v4, Sections III.3 and VI.1--VI.2.
No classification or Hecke-stack equivalence is a hypothesis.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.MeromorphicPeriodPositions

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LocalWittCoefficientFields RelativeFarguesFontaineRings MarkedUntiltingPeriodModels
open LocalCoefficientScalarFrames AnalyticTateAdicModels AffinoidPeriodRings
open AnalyticGroupTorsorSites AnalyticBundlePrestackModels AnalyticBundleModifications
open AnalyticMeromorphicCoordinates MeromorphicHeckeModels AffinoidTorsorAlgebraizationModels
open CompletedTorsorSourceFrames MeromorphicTorsorCompletion MeromorphicPeriodPositionMaps
open AlgebraicGroupPointRepresentations AnalyticProObjectSites
open MathlibExt.LinearAlgebra.LocalizedLattices

@[deprecated (since := "2026-12-03")]
alias periodPosition_frame_independence :=
  MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositions.periodPosition_frame_independence

/-- A pole chart matching a period chart: for a prime $p$, coefficient data `K` for a finite
extension $E$ of $\mathbb{Q}_p$, realization data `R` and `I`, a relative Fargues–Fontaine curve
family `A`, an untilt `T` of a perfectoid base, a source divisor `D` (an untilt divisor with its
cover by period charts), an index `i` of that cover whose curve chart pair is strongly Noetherian,
and a puncture `U` of the divisor map: a pole chart of the divisor map at `U` with the same Tate
pair as the `i`-th period chart, together with a period bridge to that chart (`PeriodBridge`: an
identification of their completed rings matching coefficients, finite quotients, $E$-scalars and
filtrations, which sends the formal parameter to a unit multiple of the period parameter). -/
public def_wanted untiltPeriodPoleChart (p : ℕ) [Fact p.Prime]
    {E : MixedField p} (K : CoefficientData p E)
    (R : AffineRealization p) (I : IntegerPresentation p K)
    (A : RelativeFFCurveFamilies.Family p K I) {S : Base p K}
    (T : Untilting p K S)
    (D : UntiltingCartierChartModels.SourceDivisor p K R I A T)
    (i : D.periods.index)
    (hV : IsStronglyNoetherian p (D.periods.chart i).chart.curve.pair)
    (U : Puncture p E.field D.divisor.map) :
    MatchedPeriodPoleChart p K R I A T D.divisor (D.periods.chart i) U

section GeneralFormalLattices

end GeneralFormalLattices

section SourcePeriods

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (K : CoefficientData p E)
  (R : AffineRealization p) (I : IntegerPresentation p K)
  (A : RelativeFFCurveFamilies.Family p K I) {S : Base p K}
  (T : Untilting p K S) (D : UntiltingCartierModels.Divisor p K R I A T)
  (V : UntiltingCartierChartModels.PeriodChart p K R I A T D)
  {X Z : ESpace p E.field} (d : Z ⟶ X) (U : Puncture p E.field d)
  (Q : PoleChart p E.field d U)
  (B : PeriodBridge p K R I A T D V d U Q)

variable (G : Over (Spec (.of E.field))) [GrpObj G]
  (H : ∀ W : ESpace p E.field, GroupDescent p E.field G W)
  (P : PullbackPreservation p E.field G H)
  (Aq : Algebraization p E.field G H Q.space)
  (Bq : FpqcPreservesTorsors E.field G (completionBaseMap p E.field d U Q))
  (F : SourceFrames p E.field G H P d U Q Aq)
  (h : IsUnit (sectionMap p E.field Q.puncture.map Q.parameter))
  (C : MeromorphicTorsorCompletion.CompletionComparison p E.field G H P d U Q Aq Bq F h)
  (M : Hecke p E.field G H P d U)
  (left : IntegralFrame p E.field G H d U Q (originalModification p E.field G H P d U M).left)
  (right : IntegralFrame p E.field G H d U Q (originalModification p E.field G H P d U M).right)

/-- Every original representation gives the actual computed period lattice image. -/
public def_wanted representedPeriodLattice
    [ReductiveGroupSchemeModels.IsReductive (Spec (.of E.field)) G]
    (n : ℕ) (ρ : Representation E.field G n) :
    PeriodGroupPositionModels.RepresentedLattice p K V.chart.refinement.untilt
      V.scalar V.parameter G ρ
        (periodElement p K R I A T D V d U Q B G H P Aq Bq F h C M left right)

end SourcePeriods

end WantedExt.AlgebraicGeometry.MeromorphicPeriodPositions
