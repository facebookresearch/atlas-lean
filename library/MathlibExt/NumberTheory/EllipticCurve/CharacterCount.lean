/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Ring

/-!
# The quadratic character and short Weierstrass point counts

## References

* Andrew V. Sutherland, [*18.783 Elliptic Curves, lecture 7: Point counting*](https://math.mit.edu/classes/18.783/2023/LectureNotes7.pdf), Fall 2023, §§7.2–7.3, pp. 2–3.
-/

namespace WeierstrassCurve.Affine

/-- **Point count as a quadratic character sum.** Over a finite field $F$ of odd order $q$, the
nonsingular curve $y^2=x^3+Ax+B$ has $q+1+\sum_{x\in F}\chi(x^3+Ax+B)$ rational points,
including infinity. Here $4A^3+27B^2\ne0$ and $\chi(0)=0$.

Source: Andrew V. Sutherland, [*18.783, lecture 7: Point counting*](https://math.mit.edu/classes/18.783/2023/LectureNotes7.pdf),
Fall 2023, §§7.2–7.3, pp. 2–3. -/
public theorem natCard_short_eq_character_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (A B : F) (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (Nat.card (Point (⟨0, 0, 0, A, B⟩ : Affine F)) : ℤ) =
      Fintype.card F + 1 + ∑ x : F, quadraticChar F (x ^ 3 + A * x + B) := by
  classical
  let W : Affine F := ⟨0, 0, 0, A, B⟩
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hΔ : W.Δ = -(2 ^ 4) * (4 * A ^ 3 + 27 * B ^ 2) := by
    simp [W, Δ, b₂, b₄, b₆, b₈]; ring
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (hΔ ▸ mul_ne_zero (neg_ne_zero.mpr
    (pow_ne_zero 4 h2)) h)⟩
  change (Nat.card W.Point : ℤ) = _
  rw [W.natCard_point_eq_natCard_affineSolutions_add_one, Nat.card_congr
    (Equiv.subtypeProdEquivSigmaSubtype W.Equation), Nat.card_sigma]
  have hf (x : F) : (Nat.card {y // W.Equation x y} : ℤ) =
      quadraticChar F (x ^ 3 + A * x + B) + 1 := by
    have hxy (y : F) : W.Equation x y ↔ y ^ 2 = x ^ 3 + A * x + B := by simp [W, equation_iff]
    rw [Nat.card_congr (Equiv.subtypeEquivRight hxy)]
    change (Nat.card ↥{y : F | y ^ 2 = _} : ℤ) = _
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    exact quadraticChar_card_sqrts hF _
  push_cast
  simp_rw [hf]
  rw [Finset.sum_add_distrib]; simp; ring

end WeierstrassCurve.Affine
