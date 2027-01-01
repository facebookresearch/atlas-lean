/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Newton polygons, mixed area and sparse Laurent polynomials in the plane

The Newton polygon of a finite set of exponent vectors in `ℤ²`, the mixed area of two Newton
polygons, and the evaluation of a sparse bivariate Laurent polynomial on the torus `(ℂ^*)²`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.BernsteinWanted

open scoped Pointwise

/-- **Newton polygon of a support.** The convex hull in `ℝ²` of a finite set `A ⊆ ℤ²` of
exponent vectors (Sturmfels, CBMS 97, Section 3.1, `New(f)`). This is the Laurent analogue of
`NewtonPolygon.newtonPolygon`, which takes a bivariate polynomial with exponents in `ℕ²`. -/
def newtonPolygon (A : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℝ) :=
  convexHull ℝ ((fun u : Fin 2 → ℤ ↦ fun i ↦ (u i : ℝ)) '' (A : Set (Fin 2 → ℤ)))

/-- **Mixed area of two Newton polygons.** For nonempty finite supports `A, B ⊆ ℤ²` with Newton
polygons `P = New(A)` and `Q = New(B)`, `M(P, Q) = area(P + Q) - area(P) - area(Q)`, with `P + Q`
the Minkowski sum and area the Lebesgue measure of `ℝ²` (Sturmfels, CBMS 97, Section 3.1, where
the mixed area is taken for polygons and is nonnegative). The Newton polygons are bounded convex
polygons, so their areas are finite and the real-valued areas below are the true ones. Points
and segments are allowed: a singleton support has mixed area `0` with every support. The formula
is not applied to arbitrary sets, where an infinite area would be read as `0` (`ℝ²` and
`[0, 1]²` would have mixed area `-1`), nor to an empty support: its Newton polygon is empty, and
the empty support and the four corners of the unit square would have mixed area `-1`. -/
def mixedArea (A B : Finset (Fin 2 → ℤ)) (_hA : A.Nonempty) (_hB : B.Nonempty) : ℝ :=
  (MeasureTheory.volume (newtonPolygon A + newtonPolygon B)).toReal -
    (MeasureTheory.volume (newtonPolygon A)).toReal -
    (MeasureTheory.volume (newtonPolygon B)).toReal

/-- **Sparse bivariate Laurent polynomial.** The function `(x, y) ↦ ∑_{u ∈ A} a_u x^{u_0} y^{u_1}`
on the torus `(ℂ^*)²`, with support `A` and coefficients `a`. -/
def sparseEval (A : Finset (Fin 2 → ℤ)) (a : A → ℂ) (z : ℂˣ × ℂˣ) : ℂ :=
  ∑ u : A, a u * ((z.1 ^ (u : Fin 2 → ℤ) 0 * z.2 ^ (u : Fin 2 → ℤ) 1 : ℂˣ) : ℂ)

end MathlibExt.AlgebraicGeometry.BernsteinWanted
