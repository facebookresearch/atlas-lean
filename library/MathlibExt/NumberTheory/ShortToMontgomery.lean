/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A short model with a half of a rational two-torsion point

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 10, Theorem 10.15.
-/

namespace WeierstrassCurve.Affine
variable {K : Type*} [Field K]

private lemma montgomery_chart {a b r B : K} (hB : B ≠ 0) (hr : r ^ 3 + a * r + b = 0)
    (h : B ^ 2 * (3 * r ^ 2 + a) = 1) (x y : K) :
    y^2 = x^3+a*x+b ↔ B*(B*y)^2 = (B*(x-r))^3+(3*r*B)*(B*(x-r))^2+B*(x-r) := by
  constructor
  · intro he; rw [mul_pow, he]; linear_combination (B^3)*hr + (B*(x-r))*h
  · intro he; apply mul_left_cancel₀ (pow_ne_zero 3 hB)
    linear_combination he - B^3*hr - (B*(x-r))*h

/-- **A Montgomery model from a rational half of a point of order two.** Let $K$ be a field of
characteristic different from two and $y^2=x^3+ax+b$ over $K$ with $4a^3+27b^2\ne0$. Let $(u,v)$ be
an affine point with $v\ne-v$, and let $(r,0)$ be a point on the curve. Suppose the tangent doubling
formula at $(u,v)$ has abscissa $r$. Then $(u-r)^2=3r^2+a$. With $B=1/(u-r)$ and $A=3rB$, we have
$B\ne0$, $A^2\ne4$, and $(x,y)\mapsto(B(x-r),By)$ identifies the affine equation with
$BY^2=X^3+AX^2+X$. The inverse coordinate substitution is $(X,Y)\mapsto(X/B+r,Y/B)$.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 10](https://math.mit.edu/classes/18.783/2025/LectureNotes10.pdf), Fall 2025, Theorem 10.15, pp. 15–16. This is the affine chart of the change of model. -/
public theorem short_to_montgomery_of_half_two_torsion [DecidableEq K] {a b u v r : K}
    (hE : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hP : v ^ 2 = u ^ 3 + a * u + b)
    (hv : v ≠ -v) (hr : r ^ 3 + a * r + b = 0)
    (hd : let W : Affine K := ⟨0, 0, 0, a, b⟩; W.addX u u (W.slope u u v v) = r) :
    let B := (u - r)⁻¹
    let A := 3 * r * B
    (u - r) ^ 2 = 3 * r ^ 2 + a ∧ B ≠ 0 ∧ A ^ 2 ≠ 4 ∧
      (∀ x y : K, y ^ 2 = x ^ 3 + a * x + b ↔
        B * (B * y) ^ 2 = (B * (x-r)) ^ 3 + A * (B * (x-r)) ^ 2 + B * (x-r)) ∧
      ∀ X Y : K, B * Y ^ 2 = X ^ 3 + A * X ^ 2 + X ↔
        (Y/B) ^ 2 = (X/B+r) ^ 3 + a * (X/B+r) + b := by
  let W : Affine K := ⟨0,0,0,a,b⟩
  have he : W.Equation u v := by simpa [W,equation_iff] using hP
  have hn : v ≠ W.negY u v := by simpa [W,negY] using hv
  change W.addX u u (W.slope u u v v) = r at hd
  rw [addX_self_of_Y_ne he hn] at hd
  have hz : 4*u^3+4*a*u+4*b ≠ 0 := by
    have h2v : v+v ≠ 0 := fun eq => hv (eq_neg_of_add_eq_zero_left eq)
    intro e; have h0 : (v+v)^2 = 0 := by linear_combination e + 4*hP
    exact h2v (sq_eq_zero_iff.mp h0)
  change _ / _ = r at hd
  simp only [W,b₂,b₄,b₆,b₈,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,
    zero_add,add_zero,sub_zero] at hd
  have hs : (u-r)^2 = 3*r^2+a := by
    have hcross : u^4-2*a*u^2-8*b*u+a^2 = r * (4*u^3+4*a*u+4*b) := by
      apply (div_eq_iff hz).mp; convert hd using 1; ring
    have H : ((u-r)^2-(3*r^2+a))^2 = 0 := by
      linear_combination hcross + (8*u+4*r)*hr
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp H)
  have fac : 4*a^3+27*b^2=(3*r^2+a)^2*(4*a+3*r^2) := by
    obtain rfl : b = -(r^3+a*r) := eq_neg_of_add_eq_zero_right hr; ring
  have hne : u-r ≠ 0 := by intro e; rw [e,zero_pow (by decide : 2 ≠ 0)] at hs; grind
  let B := (u-r)⁻¹
  have hB : B ≠ 0 := inv_ne_zero hne
  have hBs : B^2*(3*r^2+a) = 1 := by rw [← hs]; dsimp [B]; field_simp
  have hchart := montgomery_chart hB hr hBs
  refine ⟨hs,hB,?_,hchart,?_⟩
  · intro e; have hzero : 4*a+3*r^2 = 0 := by
      change (3*r*(u-r)⁻¹)^2 = 4 at e
      field_simp [hne] at e; linear_combination -e - 4*hs
    exact hE (by rw [fac,hzero,mul_zero])
  · intro X Y
    have cancel (z : K) : B * (z / B) = z := by field_simp
    simpa only [add_sub_cancel_right, cancel] using (hchart (X/B+r) (Y/B)).symm

end WeierstrassCurve.Affine
