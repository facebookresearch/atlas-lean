/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Tactic

/-!
# The class group of a smooth complex affine Weierstrass cubic is uncountable

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08, Example 3.22.
-/

namespace WeierstrassCurve.Affine

/-- **The affine coordinate ring of a smooth complex elliptic cubic has uncountable class group.**
Let $y^2=x^3+ax+b$ be nonsingular over $\mathbb C$. Its affine coordinate ring is
$\mathbb C[x,y]/(y^2-x^3-ax-b)$. The ideal class group of this ring is uncountable.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08, Example 3.22, p. 54. -/
public theorem uncountable_affine_elliptic_coordinate_class_group (a b : ℂ)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    let W : WeierstrassCurve.Affine ℂ := ⟨0,0,0,a,b⟩
    Uncountable (ClassGroup W.CoordinateRing) := by
  classical
  intro W
  have hd : W.Δ ≠ 0 := by
    have e : W.Δ= -16*(4 * a ^ 3 + 27 * b ^ 2) := by
      dsimp [W,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
        WeierstrassCurve.b₆,WeierstrassCurve.b₈]; ring
    rw [e]; exact mul_ne_zero (by norm_num) h
  have ex (x : ℂ) : ∃ y, W.Nonsingular x y := by
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+a*x+b) (by decide : 0<2)
    refine ⟨y,(equation_iff_nonsingular_of_Δ_ne_zero hd).mp ?_⟩
    simpa [equation_iff,W] using hy
  choose y H using ex
  let pt (x : ℂ) : W.Point := .some x (y x) (H x)
  have inj : Function.Injective pt := fun _ _ h => (Point.some.inj h).1
  let f (x : ℂ) : ClassGroup W.CoordinateRing := Additive.toMul (Point.toClass (pt x))
  have hf : Function.Injective f := fun _ _ e => inj (Point.toClass_injective e)
  let : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact hf.uncountable

end WeierstrassCurve.Affine
