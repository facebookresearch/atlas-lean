/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Twisted Edwards curves and their addition law

Let `k` be a field of characteristic not `2` and let `a, d ∈ k` be distinct and nonzero. The
twisted Edwards curve with coefficients `a` and `d` is the affine curve
`E_{a,d} : a x² + y² = 1 + d x² y²` (`TwistedEdwardsCurve`, with its equation
`TwistedEdwardsCurve.Equation`). Its addition law (`TwistedEdwardsCurve.add`) sends `(x₁, y₁)`
and `(x₂, y₂)` to
`((x₁ y₂ + y₁ x₂) / (1 + d x₁ x₂ y₁ y₂), (y₁ y₂ - a x₁ x₂) / (1 - d x₁ x₂ y₁ y₂))`,
with neutral element `(0, 1)`.

## Main results

* `TwistedEdwardsCurve.equation_add`: when `d x₁ x₂ y₁ y₂ ∉ {1, -1}`, the sum of two points of
  `E_{a,d}` is a point of `E_{a,d}`.
* `TwistedEdwardsCurve.ne_one_and_ne_neg_one_of_isSquare_of_not_isSquare`: if `a` is a square and
  `d` is not a square in `k`, then `d x₁ x₂ y₁ y₂ ≠ 1` and `d x₁ x₂ y₁ y₂ ≠ -1` for all pairs of
  points of `E_{a,d}` with coordinates in `k`, so the addition law is defined for every such pair
  (it is *complete*).

That the addition law is the group law of an elliptic curve is not proved here.

## Proof

For the first result, after clearing the denominators `(1 ± d x₁ x₂ y₁ y₂)²`, the equation of
the sum is a polynomial identity modulo the two curve equations; for `a = 1` this is the identity
in the proof of Bernstein and Lange's Theorem 3.1, and here it is verified directly for general `a`.
For the second, Galbraith's argument: write `a = r²` and `ε = d x₁ x₂ y₁ y₂`; if `ε = ±1` then
`(r x₁ ± ε y₁)² = d x₁² y₁² (r x₂ ± y₂)²`, so `d` is a square unless `r x₂ + y₂ = r x₂ - y₂ = 0`,
which forces `x₂ = 0` and `ε = 0`.

## References

* D. J. Bernstein, P. Birkner, M. Joye, T. Lange and C. Peters, "Twisted Edwards curves",
  *AFRICACRYPT 2008*, LNCS 5023, Springer, 2008, pp. 389–405; authors' version of 2008-03-13,
  <https://cr.yp.to/newelliptic/twisted-20080313.pdf>, Definition 2.1 (p. 3) and Section 6, "The
  Twisted Edwards Addition Law" (p. 11).
* D. J. Bernstein and T. Lange, "Faster addition and doubling on elliptic curves",
  *ASIACRYPT 2007*, LNCS 4833, Springer, 2007, pp. 29–50; authors' version of 2007-09-06,
  <https://cr.yp.to/newelliptic/newelliptic-20070906.pdf>, Theorems 3.1 and 3.3 (p. 6), the case
  `a = 1` (with their parameter `c = 1`).
* S. D. Galbraith, *Mathematics of Public Key Cryptography*, version 2.0, Chapter 9,
  <https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf>, equation (9.14) and
  Lemma 9.12.19.
-/

@[expose] public section

/-- **Twisted Edwards curve.** Let `k` be a field of characteristic not `2` and let `a, d ∈ k` be
distinct and nonzero. The twisted Edwards curve with coefficients `a` and `d` is the affine curve
`E_{a,d} : a x² + y² = 1 + d x² y²`, recorded here by its coefficients; its points are the pairs
`(x, y)` satisfying `TwistedEdwardsCurve.Equation`. An Edwards curve is a twisted Edwards curve with
`a = 1`. -/
structure TwistedEdwardsCurve (k : Type*) [Field k] [NeZero (2 : k)] where
  /-- The coefficient `a` of `a x² + y² = 1 + d x² y²`. -/
  a : k
  /-- The coefficient `d` of `a x² + y² = 1 + d x² y²`. -/
  d : k
  a_ne_zero : a ≠ 0
  d_ne_zero : d ≠ 0
  a_ne_d : a ≠ d

namespace TwistedEdwardsCurve

variable {k : Type*} [Field k] [NeZero (2 : k)] (E : TwistedEdwardsCurve k)

/-- The equation `a x² + y² = 1 + d x² y²` of the twisted Edwards curve `E_{a,d}`: the point
`(x, y) ∈ k²` lies on `E_{a,d}`. -/
def Equation (x y : k) : Prop :=
  E.a * x ^ 2 + y ^ 2 = 1 + E.d * x ^ 2 * y ^ 2

/-- **The twisted Edwards addition law.** On the twisted Edwards curve
`E_{a,d} : a x² + y² = 1 + d x² y²`, the sum of `(x₁, y₁)` and `(x₂, y₂)` is
`((x₁ y₂ + y₁ x₂) / (1 + d x₁ x₂ y₁ y₂), (y₁ y₂ - a x₁ x₂) / (1 - d x₁ x₂ y₁ y₂))`. It is meant
for `d x₁ x₂ y₁ y₂ ≠ ±1` (in Lean, division by `0` gives `0`); the neutral element is `(0, 1)`
(`TwistedEdwardsCurve.add_zero_one`), and the same formula serves for doubling. -/
def add (P Q : k × k) : k × k :=
  ((P.1 * Q.2 + P.2 * Q.1) / (1 + E.d * P.1 * Q.1 * P.2 * Q.2),
    (P.2 * Q.2 - E.a * P.1 * Q.1) / (1 - E.d * P.1 * Q.1 * P.2 * Q.2))

/-- `(0, 1)` is a right neutral element for the twisted Edwards addition law. -/
@[simp]
theorem add_zero_one (P : k × k) : E.add P (0, 1) = P := by
  simp [add]

/-- `(0, 1)` is a left neutral element for the twisted Edwards addition law. -/
@[simp]
theorem zero_one_add (P : k × k) : E.add (0, 1) P = P := by
  simp [add]

/-- `(0, 1)` lies on every twisted Edwards curve. -/
theorem equation_zero_one : E.Equation 0 1 := by
  simp [Equation]

/-- **The twisted Edwards addition law preserves the curve.** Let `k` be a field of characteristic
not `2`, let `a, d ∈ k` be distinct and nonzero, and let `(x₁, y₁)` and `(x₂, y₂)` be points of
`E_{a,d} : a x² + y² = 1 + d x² y²` with `d x₁ x₂ y₁ y₂ ∉ {1, -1}`. Then their sum
`(x₃, y₃) = ((x₁ y₂ + y₁ x₂) / (1 + d x₁ x₂ y₁ y₂), (y₁ y₂ - a x₁ x₂) / (1 - d x₁ x₂ y₁ y₂))`
satisfies `a x₃² + y₃² = 1 + d x₃² y₃²`.

For `a = 1` this is Bernstein and Lange's Theorem 3.1 (with their `c = 1`); Bernstein, Birkner,
Joye, Lange and Peters, Section 6, state it for twisted Edwards curves. -/
theorem equation_add {x₁ y₁ x₂ y₂ : k} (h₁ : E.Equation x₁ y₁) (h₂ : E.Equation x₂ y₂)
    (hp : E.d * x₁ * x₂ * y₁ * y₂ ≠ 1) (hm : E.d * x₁ * x₂ * y₁ * y₂ ≠ -1) :
    E.Equation (E.add (x₁, y₁) (x₂, y₂)).1 (E.add (x₁, y₁) (x₂, y₂)).2 := by
  unfold Equation at h₁ h₂ ⊢
  have hD₁ : 1 + E.d * x₁ * x₂ * y₁ * y₂ ≠ 0 := fun h => hm (by linear_combination h)
  have hD₂ : 1 - E.d * x₁ * x₂ * y₁ * y₂ ≠ 0 := fun h => hp (by linear_combination -h)
  have key : E.a * (x₁ * y₂ + y₁ * x₂) ^ 2 * (1 - E.d * x₁ * x₂ * y₁ * y₂) ^ 2 +
      (y₁ * y₂ - E.a * x₁ * x₂) ^ 2 * (1 + E.d * x₁ * x₂ * y₁ * y₂) ^ 2 =
      (1 + E.d * x₁ * x₂ * y₁ * y₂) ^ 2 * (1 - E.d * x₁ * x₂ * y₁ * y₂) ^ 2 +
        E.d * (x₁ * y₂ + y₁ * x₂) ^ 2 * (y₁ * y₂ - E.a * x₁ * x₂) ^ 2 := by
    linear_combination
      (-E.a ^ 2 * E.d * x₁ ^ 2 * x₂ ^ 4 * y₂ ^ 2 - 2 * E.a ^ 2 * x₂ ^ 4 * y₂ ^ 2 +
        E.a ^ 2 * x₂ ^ 4 + E.a * E.d ^ 2 * x₁ ^ 2 * x₂ ^ 4 * y₂ ^ 4 -
        E.a * E.d * x₁ ^ 2 * x₂ ^ 2 * y₂ ^ 4 - E.a * E.d * x₂ ^ 4 * y₁ ^ 2 * y₂ ^ 2 +
        2 * E.a * E.d * x₂ ^ 4 * y₂ ^ 4 - 2 * E.a * x₂ ^ 2 * y₂ ^ 4 + 4 * E.a * x₂ ^ 2 * y₂ ^ 2 +
        E.d ^ 3 * x₁ ^ 2 * x₂ ^ 4 * y₁ ^ 2 * y₂ ^ 4 + E.d ^ 2 * x₂ ^ 4 * y₁ ^ 2 * y₂ ^ 4 -
        E.d ^ 2 * x₂ ^ 4 * y₂ ^ 4 - E.d * x₂ ^ 2 * y₁ ^ 2 * y₂ ^ 4 - 2 * E.d * x₂ ^ 2 * y₂ ^ 2 +
        y₂ ^ 4) * h₁ +
      (E.a ^ 2 * E.d * x₁ ^ 4 * x₂ ^ 2 * y₂ ^ 2 + 2 * E.a ^ 2 * x₁ ^ 2 * x₂ ^ 2 * y₂ ^ 2 -
        E.a ^ 2 * x₁ ^ 2 * x₂ ^ 2 - 2 * E.a * E.d * x₁ ^ 2 * x₂ ^ 2 * y₂ ^ 2 -
        E.a * x₁ ^ 2 * y₂ ^ 2 + 2 * E.a * x₂ ^ 2 * y₁ ^ 2 * y₂ ^ 2 - E.a * x₂ ^ 2 * y₁ ^ 2 -
        2 * E.a * x₂ ^ 2 * y₂ ^ 2 + E.a * x₂ ^ 2 + E.d * x₂ ^ 2 * y₁ ^ 4 * y₂ ^ 2 -
        2 * E.d * x₂ ^ 2 * y₁ ^ 2 * y₂ ^ 2 + E.d * x₂ ^ 2 * y₂ ^ 2 - y₁ ^ 2 * y₂ ^ 2 +
        y₂ ^ 2 + 1) * h₂
  simp only [add]
  generalize 1 + E.d * x₁ * x₂ * y₁ * y₂ = A at hD₁ key ⊢
  generalize 1 - E.d * x₁ * x₂ * y₁ * y₂ = B at hD₂ key ⊢
  field_simp
  linear_combination key

/-- **The twisted Edwards addition law is complete when `a` is a square and `d` is not.** Let `k`
be a field of characteristic not `2` and let `a, d ∈ k` be distinct and nonzero, with `a` a square
in `k` and `d` not a square in `k`. For all points `(x₁, y₁)` and `(x₂, y₂)` of
`E_{a,d} : a x² + y² = 1 + d x² y²` with coordinates in `k`, `d x₁ x₂ y₁ y₂ ≠ 1` and
`d x₁ x₂ y₁ y₂ ≠ -1`; so the twisted Edwards addition law is defined for every pair of `k`-points.

This is Galbraith's Lemma 9.12.19; for `a = 1` it is Bernstein and Lange's Theorem 3.3 (with their
`c = 1`). -/
theorem ne_one_and_ne_neg_one_of_isSquare_of_not_isSquare (ha : IsSquare E.a)
    (hd : ¬ IsSquare E.d) {x₁ y₁ x₂ y₂ : k} (h₁ : E.Equation x₁ y₁) (h₂ : E.Equation x₂ y₂) :
    E.d * x₁ * x₂ * y₁ * y₂ ≠ 1 ∧ E.d * x₁ * x₂ * y₁ * y₂ ≠ -1 := by
  unfold Equation at h₁ h₂
  obtain ⟨r, hr⟩ := ha
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact E.a_ne_zero (by rw [hr, mul_zero])
  -- the common argument for `ε = 1` and `ε = -1`
  suffices h : ∀ ε : k, ε ^ 2 = 1 → E.d * x₁ * x₂ * y₁ * y₂ ≠ ε by
    exact ⟨h 1 (by ring), h (-1) (by ring)⟩
  intro ε hε heq
  have hε0 : ε ≠ 0 := by
    rintro rfl
    norm_num at hε
  have hx₁ : x₁ ≠ 0 := by rintro rfl; exact hε0 (by rw [← heq]; ring)
  have hy₁ : y₁ ≠ 0 := by rintro rfl; exact hε0 (by rw [← heq]; ring)
  -- `(r x₁ ± ε y₁)² = d x₁² y₁² (r x₂ ± y₂)²`
  have hsq : ∀ s : k, s ^ 2 = 1 →
      (r * x₁ + s * ε * y₁) ^ 2 = E.d * x₁ ^ 2 * y₁ ^ 2 * (r * x₂ + s * y₂) ^ 2 := by
    intro s hs
    linear_combination h₁ - (E.d * x₁ ^ 2 * y₁ ^ 2) * h₂ -
      (x₁ ^ 2 - E.d * x₁ ^ 2 * y₁ ^ 2 * x₂ ^ 2) * hr +
      (-(ε + E.d * x₁ * x₂ * y₁ * y₂) - 2 * r * s * x₁ * y₁) * heq +
      (y₁ ^ 2 * s ^ 2 - 1) * hε + (y₁ ^ 2 - E.d * x₁ ^ 2 * y₁ ^ 2 * y₂ ^ 2) * hs
  -- `d` would be a square
  have hsquare : ∀ s : k, s ^ 2 = 1 → r * x₂ + s * y₂ ≠ 0 → IsSquare E.d := by
    intro s hs hne
    refine ⟨(r * x₁ + s * ε * y₁) / (x₁ * y₁ * (r * x₂ + s * y₂)), ?_⟩
    have hden : x₁ * y₁ * (r * x₂ + s * y₂) ≠ 0 := mul_ne_zero (mul_ne_zero hx₁ hy₁) hne
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hden hden)]
    linear_combination (-1 : k) * hsq s hs
  by_cases hplus : r * x₂ + 1 * y₂ = 0
  · by_cases hminus : r * x₂ + (-1) * y₂ = 0
    · have hx₂ : x₂ = 0 := by
        have h2 : (2 : k) * r * x₂ = 0 := by linear_combination hplus + hminus
        rcases mul_eq_zero.mp h2 with h | h
        · exact absurd (mul_eq_zero.mp h) (by simp [hr0, NeZero.ne (2 : k)])
        · exact h
      exact hε0 (by rw [← heq, hx₂]; ring)
    · exact hd (hsquare (-1) (by ring) hminus)
  · exact hd (hsquare 1 (by ring) hplus)

end TwistedEdwardsCurve
