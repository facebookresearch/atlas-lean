/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ManifoldDifferentialFormsLocalExteriorTheory

/-!
# Tests of the exterior derivative of smooth forms on open sets

On every manifold modelled on `ℂ²ⁿ`, with no further hypothesis, the exterior derivative of smooth
forms on open sets squares to zero and commutes with restriction.
-/

namespace MathlibExtTest.AlgebraicGeometry.ManifoldDifferentialFormsLocalExteriorTheory

open MathlibExt.AlgebraicGeometry
open HyperkahlerComplexStructures SmoothDeRhamBettiBridge TopologicalSpace
open WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted
open scoped Manifold ContDiff

variable (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Ambient n) M]
  [IsManifold 𝓘(ℝ, Ambient n) ∞ M] (p : ℕ)

example (U : Opens M) (α : LocalForms n M U p) :
    localD n M U (p + 1) (localD n M U p α) = 0 :=
  Subtype.ext (LocalExteriorTheory.square U p α)

example {U V : Opens M} (h : V ≤ U) (α : LocalForms n M U p) :
    restriction n M h (p + 1) (localD n M U p α) = localD n M V p (restriction n M h p α) :=
  Subtype.ext (LocalExteriorTheory.natural U V h p α)

end MathlibExtTest.AlgebraicGeometry.ManifoldDifferentialFormsLocalExteriorTheory
