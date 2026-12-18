/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBound
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-!
# Certifying an elliptic curve point count using point orders

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 7, §§7.4–7.5.
-/

namespace WeierstrassCurve

/-- **Hasse interval certificate from point orders.**
Let $K$ be a finite field of cardinality $q$, let $E/K$ be a nonsingular Weierstrass curve,
and let $D$ be the least common multiple of the additive orders of a finite set of points of
$E(K)$. If $D^2>16q$, then a natural number $M$ equals $\#E(K)$ exactly when $D\mid M$ and
$(q+1-M)^2\le4q$, with subtraction and squaring in the integers. The count includes infinity.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 7](https://math.mit.edu/classes/18.783/2025/LectureNotes7.pdf), Fall 2025, §§7.4–7.5, pp. 3–5. The squared integer width test is derived here from the unique-multiple criterion. -/
public theorem card_point_eq_iff_hasse_lcm {K : Type*} [Field K] [Finite K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic] (S : Finset E.toAffine.Point) (M : ℕ)
    (hD : 16 * Nat.card K < (S.lcm addOrderOf) ^ 2) :
    Nat.card E.toAffine.Point = M ↔ S.lcm addOrderOf ∣ M ∧
      ((Nat.card K : ℤ) + 1 - M) ^ 2 ≤ 4 * Nat.card K := by
  let C := Nat.card E.toAffine.Point
  let q : ℤ := Nat.card K
  let := Fintype.ofFinite K
  let d : ℤ := (S.lcm addOrderOf : ℕ)
  have h0 : S.lcm addOrderOf ∣ C := Finset.lcm_dvd_iff.mpr fun P _ => addOrderOf_dvd_natCard P
  have hh := MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound E
  change (q + 1 - C)^2 ≤ 4*q at hh
  constructor
  · rintro rfl; exact ⟨h0,hh⟩
  · rintro ⟨hM, hb⟩
    change (q+1-M)^2 ≤ 4*q at hb
    change C = M
    by_contra he
    have hn : (C : ℤ) - M ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
    have hdvd : d ∣ (C : ℤ) - M := by
      dsimp only [d]; exact dvd_sub (by exact_mod_cast h0) (by exact_mod_cast hM)
    have hav : d ∣ |(C : ℤ) - M| := by
      rcases abs_choice ((C : ℤ)-M) with h | h
      · rwa [h]
      · rw [h]; exact dvd_neg.mpr hdvd
    have ha := Int.le_of_dvd (abs_pos.mpr hn) hav
    have hnonneg : 0 ≤ d := Int.natCast_nonneg _
    have hsq := pow_le_pow_left₀ hnonneg ha 2
    rw [sq_abs] at hsq
    have hw : 16*q < d^2 := by dsimp only [d,q]; exact_mod_cast hD
    nlinarith [sq_nonneg ((q+1-C)+(q+1-M))]

end WeierstrassCurve
