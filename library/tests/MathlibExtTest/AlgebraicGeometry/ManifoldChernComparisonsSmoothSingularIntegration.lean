/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsNativeSmoothSingularSource
import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsSmoothSingularIntegration

/-! # Tests for the de Rham theorem for integration over smooth singular simplices -/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
open MathlibExt.AlgebraicGeometry.RealDeRhamSingularModels
open scoped Manifold ContDiff

namespace MathlibExtTest.AlgebraicGeometry.ManifoldChernComparisonsSmoothSingularIntegration

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [ExteriorTheory ℝ (Coordinates n) M]

local instance instSmoothSingularSource : SmoothSingularSource (n := n) (M := M) :=
  native_smooth_singular_source

/-- Integration is an isomorphism from de Rham to smooth singular cohomology in every degree. -/
example [T2Space M] [SecondCountableTopology M]
    (I : SingularIntegrationSource (n := n) (M := M)) (p : ℕ) :
    IsIso (HomologicalComplex.homologyMap I.map p) := by
  have := native_smooth_singular_integration_quasiIso I
  infer_instance

/-- The map on the even de Rham quotient induced by integration is an isomorphism. -/
example [T2Space M] [SecondCountableTopology M]
    (I : SingularIntegrationSource (n := n) (M := M)) (q : ℕ)
    (Q : EvenDeRhamQuotientSource (n := n) (M := M) q) : IsIso (integratedEvenClass I q Q) := by
  have := native_smooth_singular_integration_quasiIso I
  unfold integratedEvenClass
  infer_instance

/-- The theorem applies to complex one-space, given the exterior calculus and integration. -/
example [ExteriorTheory ℝ (Coordinates 1) (Coordinates 1)]
    (I : SingularIntegrationSource (n := 1) (M := Coordinates 1)) : QuasiIso I.map :=
  native_smooth_singular_integration_quasiIso I

end MathlibExtTest.AlgebraicGeometry.ManifoldChernComparisonsSmoothSingularIntegration
