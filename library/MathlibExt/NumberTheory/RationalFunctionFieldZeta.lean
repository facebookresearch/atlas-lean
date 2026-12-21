/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card

/-!
# The affine and projective zeta series of a rational function field

The finite part of an effective divisor on the line is represented by a monic polynomial.
On the projective line the extra multiplicity at infinity is the difference between total
degree and the degree of this polynomial. The constant monic polynomial is included.

## References

* K. S. Kedlaya, *Zeta functions for function fields*, Lemma 1 and the rational function
  field example, pp. 1–2, <https://kskedlaya.org/math204c-spr15/function-field.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial PowerSeries

private abbrev FinitePart (K : Type*) [Field K] (n : ℕ) := {p : K[X] // p.Monic ∧ p.natDegree = n}
private lemma number (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    Nat.card (FinitePart K n) = (Fintype.card K)^n := by
  have e := (monicEquivDegreeLT (R := K) n).trans (degreeLTEquiv K n).toEquiv
  simpa [Nat.card_eq_fintype_card] using Nat.card_congr e

private lemma recurrence (q : ℚ) (a : ℕ → ℚ) (h : ∀ n, a (n + 1) = q * a n) (h0 : a 0 = 1) :
    (PowerSeries.mk a)*(1-PowerSeries.C q*PowerSeries.X) = 1 := by
  ext n; cases n with
  | zero => simp [mul_sub,← mul_assoc,h0]
  | succ n =>
    rw [mul_sub,mul_one,← mul_assoc]; simp [h,mul_comm]

/-- **Zeta series of the affine and projective lines over a finite field.**
Let $K$ be a finite field of order $q$, and let $A_n$ count monic polynomials of degree $n$
in $K[X]$. Let $B_n$ count these polynomials of all degrees $j\le n$, each with multiplicity
$n-j$ assigned to the point at infinity. Then $A_n=q^n$ and $B_n=1+q+\cdots+q^n$.
The two ordinary generating series have denominators $1-qT$ and $(1-T)(1-qT)$, respectively,
and numerator one. Here $T$ denotes a formal indeterminate, not a complex parameter.

Source: K. S. Kedlaya, *Zeta functions for function fields*, pp. 1–2, Lemma 1 and the
rational function field example, <https://kskedlaya.org/math204c-spr15/function-field.pdf>.
The handout states both zeta functions; the coefficient counts in this encoding are derived here. -/
public theorem rational_function_field_zeta_series (K : Type*) [Field K] [Fintype K] :
    let q := Fintype.card K
    let A := fun n ↦ Nat.card {p : K[X] // p.Monic ∧ p.natDegree = n}
    let B := fun n ↦ Nat.card ((j : Fin (n+1)) × {p : K[X] // p.Monic ∧ p.natDegree = j.val})
    (∀ n, A n = q^n ∧ B n = ∑ j ∈ Finset.range (n+1), q^j) ∧
    (PowerSeries.mk fun n ↦ (A n:ℚ))*(1-PowerSeries.C (q:ℚ)*PowerSeries.X) = 1 ∧
    (PowerSeries.mk fun n ↦ (B n:ℚ)) *
      ((1-PowerSeries.X)*(1-PowerSeries.C (q:ℚ)*PowerSeries.X)) = 1 := by
  intro q A B
  have counts (n : ℕ) : B n = ∑ j ∈ Finset.range (n+1), q^j := by
    have (j : Fin (n+1)) : Finite (FinitePart K j.val) := Finite.of_equiv _
      ((monicEquivDegreeLT (R := K) j.val).trans (degreeLTEquiv K j.val).toEquiv).symm
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Nat.card_sigma ..).trans (Finset.sum_congr rfl fun j _ ↦ number K j.val)
  have aff := recurrence (q:ℚ) (fun n ↦ (A n:ℚ)) (by
    intro n; simp only [show ∀ i, A i=q^i from number K]; push_cast; ring) (by simp [A,number])
  refine ⟨fun n ↦ ⟨number K n,counts n⟩,aff,?_⟩
  rw [← mul_assoc]; convert aff using 2
  ext n; cases n with
  | zero => simp [mul_sub,counts,number,A,q]
  | succ n =>
    rw [mul_sub,mul_one]
    simp [PowerSeries.coeff_succ_mul_X,counts,Finset.sum_range_succ,number,A,q]

end MathlibExt.NumberTheory
