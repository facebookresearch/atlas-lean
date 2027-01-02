/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsContinuousSmoothCochains
import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsNativeSmoothSingularSource

/-! # Tests for the restriction of singular cochains to smooth simplices -/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldSingularCohomologyModels
open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
open scoped Manifold ContDiff

namespace MathlibExtTest.AlgebraicGeometry.ManifoldChernComparisonsContinuousSmoothCochains

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

local instance instSmoothSingularSource : SmoothSingularSource (n := n) (M := M) :=
  native_smooth_singular_source

variable [T2Space M] [SecondCountableTopology M]

/-- Rational singular cohomology is computed by the cochains on smooth simplices, in every
degree. -/
example (p : ℕ) : IsIso (HomologicalComplex.homologyMap
    (continuousToSmoothCochains (n := n) (M := M) ℚ) p) := by
  have := native_continuous_smooth_cochains_quasiIso (n := n) (M := M) ℚ
  infer_instance

/-- A continuous singular cocycle with integer coefficients that is a coboundary on smooth simplices
represents zero. -/
example (p : ℕ) (z : (singularCochains ℤ (TopCat.of M)).homology p)
    (hz : HomologicalComplex.homologyMap (continuousToSmoothCochains (n := n) (M := M) ℤ) p z = 0) :
    z = 0 := by
  have := native_continuous_smooth_cochains_quasiIso (n := n) (M := M) ℤ
  exact (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
    (continuousToSmoothCochains (n := n) (M := M) ℤ) p)).1 (hz.trans (map_zero _).symm)

/-- The model space itself, including the zero-dimensional case. -/
example (n : ℕ) (R : Type) [CommRing R] :
    QuasiIso (continuousToSmoothCochains (n := n) (M := Coordinates n) R) :=
  native_continuous_smooth_cochains_quasiIso R

end MathlibExtTest.AlgebraicGeometry.ManifoldChernComparisonsContinuousSmoothCochains
