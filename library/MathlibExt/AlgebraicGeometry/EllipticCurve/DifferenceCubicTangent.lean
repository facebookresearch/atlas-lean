/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The tangent to a difference-of-cubes curve

## References

* F. Lemmermeyer, [*Topics in Algebraic Geometry: Elliptic Curves*, Homework 1](http://www.fen.bilkent.edu.tr/~franz/ta/ehw01.pdf),
  February 2004, problem 5, p. 1 (not read; unverified).
-/

namespace MetaMathlibExt
open Polynomial

/-- **Third intersection of a tangent with a difference-of-cubes curve.** Let $r,s$ lie in any
field $K$, with $r^3-s^3$ and $r^3+s^3$ nonzero (the nonvanishing of $r^3-s^3$ is kept for the
curve statement and is not used in the proof). On $x^3-y^3=r^3-s^3$, the line through $(r,s)$
with parametrization $(r+s^2t,s+r^2t)$ (which is the tangent line when $3\ne 0$ in $K$) gives a
double factor $t^2$ upon substitution and a third intersection at $t=-3rs/(r^3+s^3)$, with
coordinates $u=r(r^3-2s^3)/(r^3+s^3)$ and $v=s(s^3-2r^3)/(r^3+s^3)$. If $rs=0$ or the
characteristic of $K$ is $3$, this point coincides with $(r,s)$.

Source: posed as an exercise in F. Lemmermeyer,
[*Elliptic Curves*, Homework 1](http://www.fen.bilkent.edu.tr/~franz/ta/ehw01.pdf), problem 5, p. 1 (not read; unverified), via the tangent
at $(2,1)$. The general factorization and coordinates are derived here. -/
public theorem difference_cubic_tangent_third_point {K : Type*} [Field K]
    (r s : K) (_hN : r ^ 3 - s ^ 3 ≠ 0) (hD : r ^ 3 + s ^ 3 ≠ 0) :
    let N := r^3-s^3
    let D := r^3+s^3
    let T := -3*r*s/D
    let u := r*(r^3-2*s^3)/D
    let v := s*(s^3-2*r^3)/D
    (C r+C (s^2)*X)^3-(C s+C (r^2)*X)^3-C N = -C N*X^2*(C (3*r*s)+C D*X) ∧
      r+s^2*T=u ∧ s+r^2*T=v ∧ u^3-v^3=N := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

/-- **Seven as a sum of two positive rational cubes.** In $\mathbb{Q}$,
$2+1^2\cdot\frac{-3\cdot2\cdot1}{2^3+1^3}=4/3$, $1+2^2\cdot\frac{-3\cdot2\cdot1}{2^3+1^3}=-5/3$ and
$(4/3)^3+(5/3)^3=7$.

Source: posed as an exercise in F. Lemmermeyer,
[*Elliptic Curves*, Homework 1](http://www.fen.bilkent.edu.tr/~franz/ta/ehw01.pdf), problem 5, p. 1 (not read; unverified), via the tangent
to $x^3-y^3=7$ at $(2,1)$; the values $4/3$ and $-5/3$ and the representation of $7$ as
$(4/3)^3+(5/3)^3$ are derived here. -/
public theorem seven_positive_rational_cubes :
    (2:ℚ) + 1^2*(-3*2*1/(2^3+1^3)) = 4/3 ∧
      (1:ℚ) + 2^2*(-3*2*1/(2^3+1^3)) = -5/3 ∧ (4/3:ℚ)^3+(5/3:ℚ)^3=7 := by norm_num

end MetaMathlibExt
