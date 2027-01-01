/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionsPeriodModuleGeneratorMap
import MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionsRepresentedPeriodLattice

/-!
# Tests for the period lattice of a framed Hecke modification

The lattice is spanned by the period images of the columns of the framed matrix, and the trivial
representation gives the standard lattice.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.MeromorphicPeriodPositionsRepresentedPeriodLattice

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LocalWittCoefficientFields RelativeFarguesFontaineRings MarkedUntiltingPeriodModels
open LocalCoefficientScalarFrames AnalyticTateAdicModels AffinoidPeriodRings
open AnalyticGroupTorsorSites AnalyticBundlePrestackModels AnalyticBundleModifications
open AnalyticMeromorphicCoordinates MeromorphicHeckeModels AffinoidTorsorAlgebraizationModels
open MeromorphicTorsorCompletion MeromorphicPeriodPositionMaps AlgebraicGroupPointRepresentations
open PeriodGroupPositionModels
open MathlibExt.LinearAlgebra.LocalizedLattices
open WantedExt.AlgebraicGeometry.MeromorphicPeriodPositions

/-- The columns of a matrix span the image of the standard lattice. -/
private theorem map_standard {A : Type} [CommRing A] {r : A} {n : ℕ}
    (g : Matrix (Fin n) (Fin n) (FractionRing A r)) :
    (standard A r n).map (g.mulVecLin.restrictScalars A) =
      Submodule.span A (Set.range fun j i ↦ g i j) := by
  rw [standard, ← LinearMap.range_comp, LinearMap.range_eq_map, ← (Pi.basisFun A (Fin n)).span_eq,
    Submodule.map_span, ← Set.range_comp]
  congr 2
  funext j i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, standardMap]

/-- The trivial representation of dimension `n`. -/
private def trivialRepresentation (E : Type) [CommRing E] (G : Over (Spec (.of E))) [GrpObj G]
    (n : ℕ) : Representation E G n where
  app A := ConcreteCategory.ofHom (1 : (groups E G).obj A →* (linearGroups E n).obj A)
  naturality _ _ f := by
    ext g
    exact (map_one (Matrix.GeneralLinearGroup.map f.hom.toRingHom)).symm

/-- The trivial representation gives the standard lattice at every period point. -/
private theorem representedModule_trivialRepresentation {p : ℕ} [Fact p.Prime] {E : MixedField p}
    {K : CoefficientData p E} {S : Base p K} {T : Untilting p K S} {L : ScalarLift p K S T}
    {x : Parameter p K T L} {G : Over (Spec (.of E.field))} [GrpObj G]
    (g : GenericGroup p K T L x G) (n : ℕ) :
    representedModule p K T L x G (trivialRepresentation E.field G n) g = standard _ _ _ := by
  have h : (representationMatrix p K T L x G (trivialRepresentation E.field G n) g).val = 1 := rfl
  simp [representedModule, h]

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
  [ReductiveGroupSchemeModels.IsReductive (Spec (.of E.field)) G] (n : ℕ)

-- The underlying module is the represented period module of the comparison.
example (ρ : Representation E.field G n) :
    (representedPeriodLattice p K R I A T D V d U Q B G H P Aq Bq F h C M left right
      n ρ).lattice.module =
        representedPeriodModule p K R I A T D V d U Q B G H P Aq Bq F h C M left right n ρ :=
  (representedPeriodLattice p K R I A T D V d U Q B G H P Aq Bq F h C M left right n ρ).normalized

-- The period images of the columns of the framed matrix span the lattice.
example (ρ : Representation E.field G n) :
    (representedPeriodLattice p K R I A T D V d U Q B G H P Aq Bq F h C M left right
      n ρ).lattice.module =
        Submodule.span (DeRhamPlus p V.chart.refinement.untilt.affine.pair)
          (Set.range fun j i ↦ genericPeriodMap p K R I A T D V d U Q B
            (framedMatrix p E.field G H P d U Q Aq Bq F h C M left right n ρ i j)) := by
  refine ((representedPeriodLattice p K R I A T D V d U Q B G H P Aq Bq F h C M left right
    n ρ).normalized.trans (map_standard _)).trans ?_
  congr 2
  funext j i
  have hgen := congrFun (periodModule_generator_map p K R I A T D V d U Q B G H P Aq Bq F h C M
    left right n ρ (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hgen

-- The trivial representation gives the standard lattice.
example : (representedPeriodLattice p K R I A T D V d U Q B G H P Aq Bq F h C M left right
    n (trivialRepresentation E.field G n)).lattice.module =
      standard (DeRhamPlus p V.chart.refinement.untilt.affine.pair) V.parameter.value n :=
  (representedPeriodLattice p K R I A T D V d U Q B G H P Aq Bq F h C M left right
    n _).normalized.trans (representedModule_trivialRepresentation _ n)

end MathlibExtTest.AlgebraicGeometry.MeromorphicPeriodPositionsRepresentedPeriodLattice

#print axioms WantedExt.AlgebraicGeometry.MeromorphicPeriodPositions.representedPeriodLattice
