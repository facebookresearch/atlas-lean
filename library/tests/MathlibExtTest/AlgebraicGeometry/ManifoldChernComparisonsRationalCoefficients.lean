/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsRationalCoefficients
import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsNativeSmoothSingularSource

/-! # Tests for rational coefficient change on smooth singular cochains -/

open CategoryTheory Limits
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
open MathlibExt.AlgebraicGeometry.ManifoldRationalChernModels
open scoped Simplicial Manifold ContDiff

namespace MathlibExtTest.AlgebraicGeometry.ManifoldChernComparisonsRationalCoefficients

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

local instance instSmoothSingularSource : SmoothSingularSource (n := n) (M := M) :=
  native_smooth_singular_source

/-- The constant rational cochain with value `-1/2` gives the real value `-1/2` in every degree. -/
example (p : ℕ) (σ : (smoothSingularSet (n := n) (M := M)) _⦋p⦌) :
    let α : (smoothSingularCochains (n := n) (M := M) ℚ).X p :=
      Sigma.desc fun _ : (smoothSingularSet (n := n) (M := M)) _⦋p⦌ ↦
        (-1 / 2 : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ)
    let S := native_rational_singular_coefficient_source (n := n) (M := M)
    smoothCochainValue (n := n) ℝ p ((S.map.f p).hom α) σ = -1 / 2 := by
  intro α S
  rw [S.normalized]
  have h : smoothCochainValue (n := n) ℚ p α σ = -1 / 2 := by
    unfold smoothCochainValue
    dsimp only [α, SSet.ιChainComplex]
    rw [Sigma.ι_comp_desc]
    exact mul_one _
  rw [h]
  simp [rationalRealMap]

/-- Extending a vertex cochain before taking its coboundary gives the same value on each edge. -/
example (α : (smoothSingularCochains (n := n) (M := M) ℚ).X 0)
    (σ : (smoothSingularSet (n := n) (M := M)) _⦋1⦌) :
    let S := native_rational_singular_coefficient_source (n := n) (M := M)
    smoothCochainValue (n := n) ℝ 1
        (((smoothSingularCochains (n := n) (M := M) ℝ).d 0 1).hom ((S.map.f 0).hom α)) σ =
      (smoothCochainValue (n := n) ℚ 1
        (((smoothSingularCochains (n := n) (M := M) ℚ).d 0 1).hom α) σ : ℝ) := by
  intro S
  change smoothCochainValue (n := n) ℝ 1
    ((S.map.f 0 ≫ (restrictedRealCochains (n := n) (M := M)).d 0 1).hom α) σ = _
  rw [S.map.comm]
  exact S.normalized 1 _ σ

end MathlibExtTest.AlgebraicGeometry.ManifoldChernComparisonsRationalCoefficients
