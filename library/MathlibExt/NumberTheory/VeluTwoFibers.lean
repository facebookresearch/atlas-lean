/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The degree-two Vélu formula on a short model

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 5, Theorem 5.13.
-/

namespace WeierstrassCurve
variable {K : Type*} [Field K]

/-- **Affine image and nonsingularity in the degree-two Vélu formula.** Let $K$ be a field of
characteristic different from two, and let $A,B,r,x,y\in K$ satisfy $r^3+Ar+B=0$, $4A^3+27B^2\ne0$,
$y^2=x^3+Ax+B$, and $x\ne r$. Put $t=3r^2+A$, $A'=A-5t$, $B'=B-7rt$, $X=x+t/(x-r)$ and
$Y=y(1-t/(x-r)^2)$. Then $4A'^3+27B'^2\ne0$ and $Y^2=X^3+A'X+B'$.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 5](https://math.mit.edu/classes/18.783/2025/LectureNotes5.pdf), Fall 2025, Theorem 5.13, p. 7. This is the target-equation assertion on the affine chart, not the full isogeny theorem. -/
public theorem velu_two_affine_image {A B r x y : K} (h2 : (2 : K) ≠ 0)
    (hr : r ^ 3 + A * r + B = 0) (hE : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hp : y ^ 2 = x ^ 3 + A * x + B) (hx : x ≠ r) :
    let t := 3 * r ^ 2 + A
    let A' := A - 5 * t
    let B' := B - 7 * r * t
    let X := x + t / (x - r)
    let Y := y * (1 - t / (x - r) ^ 2)
    4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0 ∧ Y ^ 2 = X ^ 3 + A' * X + B' := by
  obtain rfl : B = -(r^3 + A*r) := eq_neg_of_add_eq_zero_right hr
  have hfac : 4*A^3 + 27*(-(r^3+A*r))^2 = (3*r^2+A)^2*(4*A+3*r^2) := by ring
  rw [hfac] at hE
  dsimp only; constructor
  · rw [show 4*(A-5*(3*r^2+A))^3+27*(-(r^3+A*r)-7*r*(3*r^2+A))^2 =
        -(2 : K)^4*(3*r^2+A)*(4*A+3*r^2)^2 by ring]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h2))
      (fun e => hE (by simp [e]))) (pow_ne_zero _ ((mul_ne_zero_iff.mp hE).2))
  · rw [mul_pow, hp]; field_simp [sub_ne_zero.mpr hx]; ring

/-- **Two branches of the Vélu abscissa.**
Let $K$ be a field, $r,t\in K$, and $x,z\in K$ both different from $r$. The map
$u\mapsto u+t/(u-r)$ takes the same value at $x$ and $z$ precisely when $x=z$ or
$(x-r)(z-r)=t$.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 5](https://math.mit.edu/classes/18.783/2025/LectureNotes5.pdf), Fall 2025, Theorem 5.13, p. 7. The fiber criterion is derived here from its abscissa formula. -/
public theorem velu_two_x_fibers {r t x z : K} (hx : x ≠ r) (hz : z ≠ r) :
    x + t / (x - r) = z + t / (z - r) ↔ x = z ∨ (x - r) * (z - r) = t := by
  field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hz]; grind

end WeierstrassCurve
