/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Finite.PoonenCurveQuadrics
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Tests for the two quadrics of Poonen's curve $X$
-/

set_option autoImplicit false

@[expose] public section

open MvPolynomial PoonenCurve

namespace PoonenCurveQuadricsTest

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- $\mathbb{F}_7$ has odd characteristic. -/
theorem ringChar_zmod_seven : ringChar (ZMod 7) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  decide

/-- Over $\mathbb{F}_7$ with $c = 3$ and $a = 1$, the point $x_1 = x_2 = 2$, $y_1 = y_2 = 1$ of $X$
gives the common zero $(2 : 1 : 1 : 1)$ of the two quadrics. -/
example : ∀ i, eval ![2, 1, 1, 1] (quadricsOdd (3 : ZMod 7) 1 i) = 0 :=
  (eval_quadricsOdd_eq_zero_iff_exists ringChar_zmod_seven _ _ _ _ _).2
    ⟨2, by decide, by decide, by decide⟩

/-- At that point the Jacobian minor $4c^2y_1y_2 = 36 = 1$ is nonzero. -/
example : (Matrix.of fun i j : Fin 2 => eval ![(2 : ZMod 7), 1, 1]
    (pderiv (![1, 2] j) (bind₁ ![X 0, X 1, X 2, 1] (quadricsOdd (3 : ZMod 7) 1 i)))).det ≠ 0 :=
  jacobian_minor_quadricsOdd_ne_zero ringChar_zmod_seven (by decide) 1 (by decide)

/-- In characteristic $2$, Lean's $a/2$ is $0$, so the second odd quadric is
$x_1^2 - cy_2^2 - z^2$. -/
example (c : ZMod 2) : quadricsOdd c 1 1 = X 0 ^ 2 - C c * X 2 ^ 2 - X 3 ^ 2 := by
  simp [quadricsOdd, show (2 : ZMod 2) = 0 by decide]

/-- $\mathbb{F}_2$ has characteristic $2$. -/
theorem ringChar_zmod_two : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2

/-- Over $\mathbb{F}_2$ with $c = 1$ and $a = 0$, the point $x_1 = x_2 = 0$, $y_1 = y_2 = 1$ of the
equations of $X$ gives the common zero $(0 : 0 : 1 : 1)$ of the two quadrics. -/
example : ∀ i, eval ![0, 0, 1, 1] (quadricsEven (1 : ZMod 2) 0 i) = 0 :=
  (eval_quadricsEven_eq_zero_iff ringChar_zmod_two _ _ _ _ _).2
    ⟨1, by decide, by decide, by decide⟩

/-- At that point the Jacobian minor $y_1(a + y_1) = 1$ is nonzero. -/
example : (Matrix.of fun i j : Fin 2 => eval ![(0 : ZMod 2), 0, 1]
    (pderiv (![0, 1] j) (bind₁ ![X 0, X 1, X 2, 1] (quadricsEven (1 : ZMod 2) 0 i)))).det ≠ 0 :=
  jacobian_minor_quadricsEven_ne_zero ringChar_zmod_two 1 0 (by decide)

/-- Both quadrics are homogeneous of degree $2$. -/
example (c a : ℚ) (i : Fin 2) :
    (quadricsOdd c a i).IsHomogeneous 2 ∧ (quadricsEven c a i).IsHomogeneous 2 :=
  ⟨isHomogeneous_quadricsOdd c a i, isHomogeneous_quadricsEven c a i⟩

#check @PoonenCurve.eval_quadricsOdd_eq_zero_iff

end PoonenCurveQuadricsTest
