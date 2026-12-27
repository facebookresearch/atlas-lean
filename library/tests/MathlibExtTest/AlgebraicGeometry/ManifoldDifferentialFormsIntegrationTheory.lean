/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ManifoldDifferentialFormsIntegrationTheory

open MathlibExt.AlgebraicGeometry
open ManifoldDifferentialForms KahlerClassGeometry CoordinateFormIntegrals
open WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted
open scoped Manifold ContDiff

namespace MathlibExtTest.AlgebraicGeometry.ManifoldDifferentialFormsIntegrationTheory

-- Adding an exact two-form does not change the integral on a complex curve.
example (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
    [IsManifold 𝓘(ℝ, Coordinates 1) ∞ M] [IsManifold 𝓘(ℂ, Coordinates 1) ∞ M]
    [ExteriorTheory ℝ (Coordinates 1) M] (C : RealCoordinateMap 1) (A : IntegrationAtlas 1 M)
    (α : Forms 1 M 2) (β : Forms 1 M 1) :
    integral 1 M C A (α + d ℝ (Coordinates 1) M 1 β) = integral 1 M C A α := by
  have h := integrationTheory 1 M C A
  have hz : integral 1 M C A (d ℝ (Coordinates 1) M 1 β) = 0 := h.stokes 1 rfl β
  rw [h.add, hz, add_zero]

-- In dimension zero the density is still integrable and the integral is homogeneous.
example (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates 0) M]
    [IsManifold 𝓘(ℝ, Coordinates 0) ∞ M] [IsManifold 𝓘(ℂ, Coordinates 0) ∞ M]
    [ExteriorTheory ℝ (Coordinates 0) M] (C : RealCoordinateMap 0) (A : IntegrationAtlas 0 M)
    (f : Forms 0 M 0) (i : Fin A.count) (c : ℝ) :
    MeasureTheory.Integrable (chartDensity 0 M C A f i) ∧
      integral 0 M C A (c • f) = c * integral 0 M C A f := by
  have h := integrationTheory 0 M C A
  exact ⟨h.integrable f i, h.smul c f⟩

end MathlibExtTest.AlgebraicGeometry.ManifoldDifferentialFormsIntegrationTheory
