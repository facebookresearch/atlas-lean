/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ComplexPointsSmoothCharts

/-!
# Tests for holomorphic charts on the complex points of a smooth scheme
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.ComplexPointsSmoothCharts

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification

/-- An open subscheme of the point has holomorphic charts with values in `ℂ^0`. -/
example {Y : Scheme.{0}} (y : Y ⟶ Spec (.of ℂ)) [IsOpenImmersion y] (x : ComplexPoints y) :
    ∃ φ : OpenPartialHomeomorph (ComplexPoints y) (Fin 0 → ℂ),
      x ∈ φ.source ∧ IsHolomorphicChart φ :=
  exists_holomorphicChart x

/-- The derivative of `z ↦ z₀ z₁` at `(1, 2)` is `2 dz₀ + dz₁`. -/
example : HasStrictFDerivAt (𝕜 := ℂ)
    (fun w : Fin 2 → ℂ => MvPolynomial.eval w (MvPolynomial.X 0 * MvPolynomial.X 1))
    ((2 : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 +
      (1 : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1) ![1, 2] := by
  have h := hasStrictFDerivAt_eval (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)
    ![1, 2]
  simpa [Fin.sum_univ_two, MvPolynomial.pderiv_X, Pi.single_apply] using h

end MathlibExtTest.AlgebraicGeometry.ComplexPointsSmoothCharts
