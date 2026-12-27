/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ConjugateCanonicalCarrier

/-! # Tests for the canonical carrier of the conjugate opposite differential ring -/

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry
open CompactSupportIndSheaves NativeIndDifferentialContexts
open DifferentialOperatorSheaves DifferentialOperatorScalars RightDifferentialModules
open WantedExt.AlgebraicGeometry.NativeAnalyticIndConstructionWanted
open scoped Manifold ContDiff

variable (M : Type) [TopologicalSpace M]
  [HasSheafify (Opens.grothendieckTopology M) RingCat.{0}]
  [HasSheafify (Opens.grothendieckTopology M) (ModuleCat.{0} ℂ)]
  [CompactSheafSource ℂ (TopCat.of M)] [IndSpaceSource (TopCat.of M)]
  (n : ℕ) [ChartedSpace (TemperedDistributionSectionModels.ComplexCoordinates n) M]
  [IsManifold 𝓘(ℂ, TemperedDistributionSectionModels.ComplexCoordinates n) ∞ M]
  [DifferentialBetaSource M (analyticConjugateCoefficients n M)]
  [OppositeDifferentialBetaSource M (analyticConjugateCoefficients n M)]

-- The canonical map preserves the prescribed complex constants.
example (U : Opens M) (c : ℂ) :
    let O := analyticConjugateCoefficients n M
    ((actual_conjugate_canonical_carrier M n).map.hom.app (op U)).hom
      (oppositeDifferentialConstant M O U c) =
        DifferentialComplexScalarModels.differentialConstant M O U c := by
  intro O
  exact (actual_conjugate_canonical_carrier M n).unop_value U
    (scalarFinite ℂ M O U (algebraMap ℂ (O.obj (op U)) c))

-- Multiplication of the opposite sections reverses the order of the two operators.
example (U : Opens M) (P Q : finiteOperatorRing ℂ M (analyticConjugateCoefficients n M) U) :
    let O := analyticConjugateCoefficients n M
    ((actual_conjugate_canonical_carrier M n).map.hom.app (op U)).hom
      (rightOperatorValue ℂ M O U P * rightOperatorValue ℂ M O U Q) =
        ((toSheafify (Opens.grothendieckTopology M) (operatorPresheaf ℂ M O)).app (op U)).hom
          (Q * P) := by
  intro O
  have h : rightOperatorValue ℂ M O U P * rightOperatorValue ℂ M O U Q =
      rightOperatorValue ℂ M O U (Q * P) :=
    (map_mul ((toSheafify (Opens.grothendieckTopology M) (rightOperatorPresheaf ℂ M O)).app
      (op U)).hom (MulOpposite.op P) (MulOpposite.op Q)).symm
  rw [h]
  exact (actual_conjugate_canonical_carrier M n).unop_value U (Q * P)
