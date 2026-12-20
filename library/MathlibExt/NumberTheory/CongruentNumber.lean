/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Congruent numbers

A natural number $n$ is *congruent* if it is the area of a right triangle whose three sides are
rational numbers. This file defines congruent numbers and the curve
$E_n : y^2 = x^3 - n^2 x$, and proves that a positive integer $n$ is congruent exactly when
$E_n$ has a rational point $(x, y)$ with $y \neq 0$. It also records that $5$, $6$ and $7$ are
congruent and that $2$ is not.

## Main definitions

* `IsCongruentNumber n`: the natural number `n` is the area of a right triangle with rational
  sides.
* `WeierstrassCurve.congruentNumberCurve n`: the Weierstrass curve $y^2 = x^3 - n^2 x$.

## Main statements

* `isCongruentNumber_iff_exists_equation`: for $n > 0$, $n$ is congruent if and only if
  $y^2 = x^3 - n^2 x$ has a rational solution with $y \neq 0$.
* `isCongruentNumber_five`, `isCongruentNumber_six`, `isCongruentNumber_seven`.
* `not_isCongruentNumber_two`: $2$ is not congruent.

## Implementation notes

For `not_isCongruentNumber_two`, a rational point $(x, y)$ of $y^2 = x^3 - 4x$ with $y \neq 0$
gives $u = y / (2x) \neq 0$ and $v = x / 2 - u^2$ with $v^2 = u^4 + 1$; clearing denominators
contradicts Fermat's theorem that $a^4 + b^4 = c^2$ has no solution in nonzero integers
(`not_fermat_42`).

## References

* J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006,
  https://www.jmilne.org/math/Books/ectext6.pdf, Introduction, "Congruent numbers", pp. 2–3.
* K. Conrad, *The congruent number problem*,
  https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf, Definition 1.1,
  Theorem 4.1 and the discussion after Remark 4.2, Examples 3.2, 4.4 and 4.5.
-/

@[expose] public section

/-- **Congruent number.** A natural number $n$ is *congruent* if there are rational numbers
$a, b, c > 0$ with $a^2 + b^2 = c^2$ and $\tfrac12 ab = n$: $n$ is the area of a right triangle
with rational legs $a, b$ and rational hypotenuse $c$.

Source: J. S. Milne, *Elliptic Curves*, Introduction, "Congruent numbers", p. 2; K. Conrad,
*The congruent number problem*, Definition 1.1 (stated there for positive rational $n$). -/
def IsCongruentNumber (n : ℕ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n

namespace WeierstrassCurve

variable {R : Type*} [CommRing R]

/-- **The congruent number curve.** For an element $n$ of a commutative ring $R$, the
Weierstrass curve $E_n : y^2 = x^3 - n^2 x$ over $R$, with $a_1 = a_2 = a_3 = a_6 = 0$ and
$a_4 = -n^2$.

Source: K. Conrad, *The congruent number problem*, §4. -/
def congruentNumberCurve (n : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -n ^ 2
  a₆ := 0

/-- **The equation of the congruent number curve.** A pair $(x, y)$ satisfies the Weierstrass
equation of $E_n$ exactly when $y^2 = x^3 - n^2 x$.

Derived here from the definition of $E_n$. -/
theorem congruentNumberCurve_equation_iff (n x y : R) :
    (congruentNumberCurve n).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - n ^ 2 * x := by
  rw [Affine.equation_iff]
  simp only [congruentNumberCurve]
  constructor <;> intro h <;> linear_combination h

/-- **The discriminant of the congruent number curve.** The discriminant of
$E_n : y^2 = x^3 - n^2 x$ is $64 n^6$.

Derived here from the formula for the discriminant of a Weierstrass equation. -/
theorem congruentNumberCurve_Δ (n : R) : (congruentNumberCurve n).Δ = 64 * n ^ 6 := by
  simp only [congruentNumberCurve, Δ, b₂, b₄, b₆, b₈]
  ring

/-- **The congruent number curve is elliptic.** Over a field $K$ in which $2 \neq 0$, the curve
$E_n : y^2 = x^3 - n^2 x$ is an elliptic curve for every $n \neq 0$: its discriminant $64 n^6$ is
nonzero.

Derived here from $\Delta(E_n) = 64 n^6$. -/
theorem isElliptic_congruentNumberCurve {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : K}
    (hn : n ≠ 0) : (congruentNumberCurve n).IsElliptic := by
  refine ⟨IsUnit.mk0 _ ?_⟩
  rw [congruentNumberCurve_Δ, show (64 : K) = 2 ^ 6 by norm_num]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hn)

instance (n : ℕ) [NeZero n] : (congruentNumberCurve (n : ℚ)).IsElliptic :=
  isElliptic_congruentNumberCurve two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))

end WeierstrassCurve

open WeierstrassCurve

/-- From a rational right triangle of area $n$, Conrad's point $(nb/(c-a), 2n^2/(c-a))$. -/
private theorem exists_equation_of_triangle {n a b c : ℚ} (hb : 0 < b)
    (habc : a ^ 2 + b ^ 2 = c ^ 2) (hab : a * b / 2 = n) (hn : 0 < n) :
    ∃ x y : ℚ, y ^ 2 = x ^ 3 - n ^ 2 * x ∧ y ≠ 0 := by
  have hca : c - a ≠ 0 := by
    intro h
    have hc : c = a := by linarith
    rw [hc] at habc
    nlinarith
  refine ⟨n * b / (c - a), 2 * n ^ 2 / (c - a), ?_, by positivity⟩
  have key : (n * b) ^ 3 - n ^ 2 * (n * b) * (c - a) ^ 2 - (2 * n ^ 2) ^ 2 * (c - a) = 0 := by
    rw [← hab]
    linear_combination (a ^ 3 * b ^ 4 / 8) * habc
  have h : (n * b / (c - a)) ^ 3 - n ^ 2 * (n * b / (c - a)) - (2 * n ^ 2 / (c - a)) ^ 2 =
      ((n * b) ^ 3 - n ^ 2 * (n * b) * (c - a) ^ 2 - (2 * n ^ 2) ^ 2 * (c - a)) / (c - a) ^ 3 := by
    field_simp
  rw [key, zero_div] at h
  linear_combination -h

/-- From a point with $y \ne 0$, Conrad's triangle $((x^2 - n^2)/y, 2nx/y, (x^2 + n^2)/y)$, with
signs removed. -/
private theorem exists_triangle_of_equation {n x y : ℚ} (hn : 0 < n)
    (hxy : y ^ 2 = x ^ 3 - n ^ 2 * x) (hy : y ≠ 0) :
    ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n := by
  set a := (x ^ 2 - n ^ 2) / y
  set b := 2 * n * x / y
  set c := (x ^ 2 + n ^ 2) / y
  have habc : a ^ 2 + b ^ 2 = c ^ 2 := by
    simp only [a, b, c]
    field_simp
    ring
  have hab : a * b = 2 * n := by
    have h : a * b = (x ^ 2 - n ^ 2) * (2 * n * x) / y ^ 2 := by
      simp only [a, b]
      ring
    rw [h, div_eq_iff (pow_ne_zero 2 hy)]
    linear_combination (-(2 * n)) * hxy
  have ha : a ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hab
    linarith
  have hb : b ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hab
    linarith
  have hc : c ≠ 0 := div_ne_zero (by positivity) hy
  refine ⟨|a|, |b|, |c|, abs_pos.mpr ha, abs_pos.mpr hb, abs_pos.mpr hc, ?_, ?_⟩
  · simpa only [sq_abs] using habc
  · rw [← abs_mul, hab, abs_of_pos (by linarith)]
    ring

/-- **Congruent numbers and the curve $y^2 = x^3 - n^2 x$.** A positive integer $n$ is a
congruent number if and only if there are rational numbers $x, y$ with $y \neq 0$ satisfying
$y^2 = x^3 - n^2 x$, that is, if and only if the elliptic curve $E_n : y^2 = x^3 - n^2 x$ has a
rational point $(x, y)$ with $y \neq 0$.

Source: K. Conrad, *The congruent number problem*, Theorem 4.1 and the discussion after
Remark 4.2. -/
theorem isCongruentNumber_iff_exists_equation {n : ℕ} (hn : 0 < n) :
    IsCongruentNumber n ↔
      ∃ x y : ℚ, (congruentNumberCurve (n : ℚ)).toAffine.Equation x y ∧ y ≠ 0 := by
  simp only [congruentNumberCurve_equation_iff]
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨a, b, c, -, hb, -, habc, hab⟩
    exact exists_equation_of_triangle hb habc hab hn'
  · rintro ⟨x, y, hxy, hy⟩
    exact exists_triangle_of_equation hn' hxy hy

/-- **$5$ is a congruent number.** The right triangle with legs $3/2$ and $20/3$ and
hypotenuse $41/6$ has area $5$.

Source: K. Conrad, *The congruent number problem*, Example 4.4. -/
theorem isCongruentNumber_five : IsCongruentNumber 5 :=
  ⟨3 / 2, 20 / 3, 41 / 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **$6$ is a congruent number.** The right triangle with legs $3$ and $4$ and hypotenuse $5$
has area $6$.

Source: K. Conrad, *The congruent number problem*, Example 3.2. -/
theorem isCongruentNumber_six : IsCongruentNumber 6 :=
  ⟨3, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **$7$ is a congruent number.** The right triangle with legs $24/5$ and $35/12$ and
hypotenuse $337/60$ has area $7$.

Source: K. Conrad, *The congruent number problem*, Example 4.5. -/
theorem isCongruentNumber_seven : IsCongruentNumber 7 :=
  ⟨24 / 5, 35 / 12, 337 / 60, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **$2$ is not a congruent number.** No right triangle with rational sides has area $2$.

Source: J. S. Milne, *Elliptic Curves*, Introduction, "Congruent numbers", p. 3 (attributed
there to Fermat). -/
theorem not_isCongruentNumber_two : ¬ IsCongruentNumber 2 := by
  rw [isCongruentNumber_iff_exists_equation two_pos]
  rintro ⟨x, y, hxy, hy⟩
  rw [congruentNumberCurve_equation_iff] at hxy
  push_cast at hxy
  have hx : x ≠ 0 := by
    rintro rfl
    apply hy
    simpa using hxy
  set u := y / (2 * x) with hu
  set v := x / 2 - u ^ 2 with hv
  have hy2 : y = 2 * u * x := by
    simp only [hu]
    field_simp
  have h1 : x ^ 2 - 4 * u ^ 2 * x - 4 = 0 := by
    have h : x * (x ^ 2 - 4 * u ^ 2 * x - 4) = 0 := by
      rw [hy2] at hxy
      linear_combination -hxy
    exact (mul_eq_zero.mp h).resolve_left hx
  have huv : v ^ 2 = u ^ 4 + 1 := by
    rw [hv]
    linear_combination h1 / 4
  have hu0 : u ≠ 0 := div_ne_zero hy (mul_ne_zero two_ne_zero hx)
  have hnum : u.num ≠ 0 := Rat.num_ne_zero.mpr hu0
  have hden : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
  have hsq : (v * u.den ^ 2) ^ 2 = ((u.num ^ 4 + (u.den : ℤ) ^ 4 : ℤ) : ℚ) := by
    calc (v * u.den ^ 2) ^ 2 = (u * u.den) ^ 4 + (u.den : ℚ) ^ 4 := by
          rw [mul_pow, huv]
          ring
      _ = _ := by
          rw [Rat.mul_den_eq_num]
          push_cast
          ring
  obtain ⟨k, hk⟩ := Rat.isSquare_intCast_iff.mp ⟨v * u.den ^ 2, by rw [← hsq]; ring⟩
  exact not_fermat_42 (c := k) hnum (Int.natCast_ne_zero.mpr u.den_nz) (by rw [hk]; ring)
