/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionMaps
public import MathlibExt.AlgebraicGeometry.ReductiveGroupSchemeModels
import MathlibExt.AlgebraicGeometry.PeriodGroupPositionsRepresentedLattice

/-!
# The period lattice of a framed Hecke modification

Let `G` be a reductive group scheme over a finite extension `E` of `ℚ_p`, `V` a period chart of an
untilt divisor, `Q` a pole chart with a period bridge to `V`, and `M` a meromorphic Hecke
modification of `G`-bundles with integral frames of its two bundles on `Q`. For every
`n`-dimensional representation `ρ` of `G`, `representedPeriodLattice` is the lattice over the period
ring `B_dR⁺` of the untilt of `V` whose underlying module is the image of `(B_dR⁺)ⁿ` under the
matrix of `ρ` at the period element of `M` in these frames. Reductivity is part of the statement;
the construction does not use it.

## References

* [L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*
  (§III.3 and §§VI.1–VI.2)][farguesScholzeGeometrizationV4] (not read; unverified).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.MeromorphicPeriodPositions

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LocalWittCoefficientFields RelativeFarguesFontaineRings MarkedUntiltingPeriodModels
open LocalCoefficientScalarFrames AnalyticTateAdicModels
open AnalyticGroupTorsorSites AnalyticBundlePrestackModels AnalyticBundleModifications
open AnalyticMeromorphicCoordinates MeromorphicHeckeModels AffinoidTorsorAlgebraizationModels
open MeromorphicTorsorCompletion MeromorphicPeriodPositionMaps AlgebraicGroupPointRepresentations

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
@[nolint unusedArguments] -- Reductivity is part of the statement; see the module docstring.
public def representedPeriodLattice
    [ReductiveGroupSchemeModels.IsReductive (Spec (.of E.field)) G]
    (n : ℕ) (ρ : Representation E.field G n) :
    PeriodGroupPositionModels.RepresentedLattice p K V.chart.refinement.untilt
      V.scalar V.parameter G ρ
        (periodElement p K R I A T D V d U Q B G H P Aq Bq F h C M left right) :=
  PeriodGroupPositions.representedLattice p K _ V.scalar V.parameter G n ρ _

end WantedExt.AlgebraicGeometry.MeromorphicPeriodPositions
