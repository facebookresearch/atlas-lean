/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Ring

/-!
# Point counts on congruent-number curves

We count the affine solutions by their $x$-coordinates. The quadratic characters of the
values at $x$ and $-x$ cancel, leaving one affine point per element of the field on average.

## References

* Larry Rolen, [*Modular Forms Lecture 8: Torsion Points on the Congruent Number Elliptic
  Curves*](https://math.vanderbilt.edu/rolenl/ModularFormsLecture8.pdf), Fall 2020,
  first lemma on p. 2 (specialized to prime fields).
-/

namespace WeierstrassCurve.Affine

/-- **Point count on a congruent-number curve.** Let $p$ be a prime congruent to $3$ modulo $4$
  and $n$ a natural number with $p\nmid 2n$. The curve $y^2=x^3-n^2x$ over $\mathbb F_p$
  has $p+1$ points, including the point at infinity.

Source: Larry Rolen,
[*Modular Forms Lecture 8*](https://math.vanderbilt.edu/rolenl/ModularFormsLecture8.pdf),
Fall 2020, first lemma on p. 2, specialized to prime fields. -/
public theorem natCard_point_congruentNumberCurve (p n : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (hn : ¬ p ∣ 2 * n) :
    Nat.card (Point (⟨0, 0, 0, -(n : ZMod p) ^ 2, 0⟩ : Affine (ZMod p))) = p + 1 := by
  classical
  let W : Affine (ZMod p) := ⟨0, 0, 0, -(n : ZMod p) ^ 2, 0⟩
  have hΔ : W.Δ = (2 * (n : ZMod p)) ^ 6 := by
    simp [W, Δ, b₂, b₄, b₆, b₈]
    ring
  let : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr <| hΔ ▸ pow_ne_zero 6 (by
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff (2 * n) p).mp hn))⟩
  change Nat.card W.Point = _
  rw [W.natCard_point_eq_natCard_affineSolutions_add_one, Nat.card_congr
    (Equiv.subtypeProdEquivSigmaSubtype W.Equation), Nat.card_sigma]
  let f (x : ZMod p) := x ^ 3 - (n : ZMod p) ^ 2 * x
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hfiber (x : ZMod p) : (Nat.card {y // W.Equation x y} : ℤ) =
      quadraticChar (ZMod p) (f x) + 1 := by
    have heq (y : ZMod p) : W.Equation x y ↔ y ^ 2 = f x := by
      simp [equation_iff, W, f, sub_eq_add_neg]
    rw [Nat.card_congr (Equiv.subtypeEquivRight heq)]
    change (Nat.card ↥{y : ZMod p | y ^ 2 = f x} : ℤ) = _
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    exact quadraticChar_card_sqrts hchar (f x)
  have hsum : ∑ x, quadraticChar (ZMod p) (f x) = 0 := by
    apply quadraticChar_sum_comp_eq_zero_of_odd
    · simp [FiniteField.isSquare_neg_one_iff, ZMod.card, hp]
    · intro x; dsimp [f]; ring
  congr 1
  exact_mod_cast (show (∑ x, (Nat.card {y // W.Equation x y} : ℤ)) = (p : ℤ) by
    simp_rw [hfiber]
    rw [Finset.sum_add_distrib, hsum]
    simp [ZMod.card])

end WeierstrassCurve.Affine
