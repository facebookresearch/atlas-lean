/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import MathlibExt.NumberTheory.CongruentNumber
import Mathlib.Tactic.NormNum

/-! # The area-210 secant construction -/

namespace MetaMathlibExt
open WeierstrassCurve.Affine

/-- **Adding the points of two integral right triangles of area 210.**
Let $W$ be the congruent number curve $E_{210} : y^2=x^3-210^2x$ over $\mathbb{Q}$
(`WeierstrassCurve.congruentNumberCurve 210`), and send a pair $(x,y)$ of rationals
to the triple $((x^2-210^2)/y,\ 420x/y,\ (x^2+210^2)/y)$. The points $(1260,44100)$,
$(525,11025)$ and $(240,1800)$ are nonsingular points of $W$, and in the group of points of
$W$ the sum of the first two is $(240,1800)$. The line $y=45x-12600$ passes through
$(1260,44100)$, $(525,11025)$ and $(240,-1800)$, the reflection of the sum in the $x$-axis.
The triple map sends the three points $(1260,44100)$, $(525,11025)$, $(240,1800)$ to
$(35,12,37)$, $(21,20,29)$ and $(15/2,56,113/2)$, and $(15/2)^2+56^2=(113/2)^2$ and
$\frac{15}{2}\cdot 56/2=210$.

Source: K. Conrad, [*The congruent number problem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf),
Theorem 4.1 (not read; unverified) for the map from points to triangles; Example 4.6,
pp. 6–7, and Figure 4, p. 8, for this example; Remark 4.10 (not read; unverified) for the
group-law reading. The explicit secant line and the equality of the group sum are proved
here. -/
public theorem area_210_secant_adds_two_integral_triangles :
    let W := (WeierstrassCurve.congruentNumberCurve (210 : ℚ)).toAffine
    let triangle (x y : ℚ) := ((x ^ 2 - 210 ^ 2) / y, 420 * x / y, (x ^ 2 + 210 ^ 2) / y)
    let line (x : ℚ) := 45 * x - 12600
    ∃ (hP : W.Nonsingular 1260 44100) (hQ : W.Nonsingular 525 11025)
        (hS : W.Nonsingular 240 1800),
      Point.some 1260 44100 hP + Point.some 525 11025 hQ = Point.some 240 1800 hS ∧
      line 1260 = 44100 ∧ line 525 = 11025 ∧ line 240 = -1800 ∧
      triangle 1260 44100 = (35, 12, 37) ∧ triangle 525 11025 = (21, 20, 29) ∧
      triangle 240 1800 = (15 / 2, 56, 113 / 2) ∧
      (15 / 2 : ℚ) ^ 2 + 56 ^ 2 = (113 / 2) ^ 2 ∧ (15 / 2 : ℚ) * 56 / 2 = 210 := by
  let W := (WeierstrassCurve.congruentNumberCurve (210 : ℚ)).toAffine
  have P : W.Nonsingular 1260 44100 := by rw [nonsingular_iff,equation_iff]; decide +kernel
  have Q : W.Nonsingular 525 11025 := by rw [nonsingular_iff,equation_iff]; decide +kernel
  have S : W.Nonsingular 240 1800 := by rw [nonsingular_iff,equation_iff]; decide +kernel
  refine ⟨P,Q,S,?_,by decide +kernel⟩
  rw [Point.add_of_X_ne (by decide : (1260:ℚ) ≠ 525),Point.some.injEq]; decide +kernel

end MetaMathlibExt
