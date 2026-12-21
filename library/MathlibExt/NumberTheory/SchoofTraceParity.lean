/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Ring

/-!
# Schoof's trace test at two

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 8, §8.1.
-/

namespace WeierstrassCurve.Affine
open Polynomial
open scoped Polynomial

private lemma gcd_pos {K : Type*} [Field K] [Fintype K] [DecidableEq K] (f : K[X]) :
    0 < (EuclideanDomain.gcd f (X ^ Fintype.card K - X)).natDegree ↔ ∃ x : K, f.IsRoot x := by
  let P : K[X] := X ^ Fintype.card K - X
  let g := EuclideanDomain.gcd f P
  have hP : P ≠ 0 := X_pow_sub_X_ne_zero Fintype.one_lt_card
  have hgd : g ∣ P := EuclideanDomain.gcd_dvd_right ..
  have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero hP hgd
  have hsplit : Splits P := by
    simpa [P] using (FiniteField.isSplittingField_sub K K).splits
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (hsplit.of_dvd hP hgd).exists_eval_eq_zero (degree_ne_of_natDegree_ne h.ne')
    exact ⟨x, dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr (show g.IsRoot x from hx)).trans
      (EuclideanDomain.gcd_dvd_left ..))⟩
  · rintro ⟨x,hx⟩
    have hxr : P.IsRoot x := by simp [IsRoot.def,P,FiniteField.pow_card]
    have hd : X-C x ∣ g := EuclideanDomain.dvd_gcd (dvd_iff_isRoot.mpr hx) (dvd_iff_isRoot.mpr hxr)
    change 1 ≤ g.natDegree
    simpa only [natDegree_X_sub_C] using natDegree_le_of_dvd hd hg

/-- **The trace-parity test for a short elliptic curve.**
Let $K$ be a finite field of odd characteristic with $q$ elements, and let $E$ be a nonsingular
short Weierstrass curve $y^2=x^3+Ax+B$ over $K$. The integer trace $t=q+1-\#E(K)$ is even
exactly when the polynomial $\gcd(X^3+AX+B,X^q-X)$ over $K$ has positive degree. The group
$E(K)$ includes the point at infinity; $X$ denotes the polynomial indeterminate.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 8](https://math.mit.edu/classes/18.783/2025/LectureNotes8.pdf), Fall 2025, §8.1, pp. 1–2. -/
public theorem frobeniusTrace_even_iff_gcd_pos {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (hchar : ringChar K ≠ 2)
    (h₁ : E.a₁ = 0) (h₂ : E.a₂ = 0) (h₃ : E.a₃ = 0) :
    Even E.frobeniusTrace ↔ 0 < (EuclideanDomain.gcd
      (X ^ 3 + C E.a₄ * X + C E.a₆) (X ^ Fintype.card K - X)).natDegree := by
  classical
  let := Fintype.ofFinite E.Point
  have hodd := FiniteField.odd_card_of_char_ne_two hchar
  have htwo : (2 : K) ≠ 0 := Ring.two_ne_zero hchar
  have hpar : Even E.frobeniusTrace ↔ 2 ∣ Nat.card E.Point := by
    rw [frobeniusTrace_eq, Nat.card_eq_fintype_card (α := K), even_iff_two_dvd]; omega
  rw [hpar, gcd_pos]
  have root (x : K) : (X^3+C E.a₄*X+C E.a₆).IsRoot x ↔ E.twoTorsionPolynomial.toPoly.IsRoot x := by
    simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_mul, eval_C,
      eval_toPoly_twoTorsionPolynomial, b₂, b₄, b₆, h₁, h₂, h₃]
    have hfour : (4 : K) ≠ 0 := by
      simpa only [show (4 : K) = 2*2 by ring] using mul_ne_zero htwo htwo
    constructor <;> intro h <;> grind
  constructor
  · intro hd
    obtain ⟨P,hP⟩ := exists_prime_addOrderOf_dvd_card' (G := E.Point) 2 hd
    obtain ⟨hadd,hne⟩ := addOrderOf_eq_prime_iff.mp hP
    cases P with
    | zero => exact (hne rfl).elim
    | some x y hns =>
      exact ⟨x, (root x).mpr (Point.isRoot_twoTorsionPolynomial_of_add_self hns
        (by simpa only [two_nsmul] using hadd))⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,hns,hadd⟩ := (Point.isRoot_twoTorsionPolynomial_iff ⟨htwo⟩ E.isUnit_Δ.ne_zero x).mp
      ((root x).mp hx)
    have he : addOrderOf (Point.some x y hns) = 2 := addOrderOf_eq_prime
      (by simpa only [two_nsmul] using hadd) (Point.some_ne_zero hns)
    exact he ▸ addOrderOf_dvd_natCard (Point.some x y hns)

end WeierstrassCurve.Affine
