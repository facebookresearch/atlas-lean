/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot

/-! # Coordinate polynomials over the dual numbers

Write `T` for the indeterminate in the coefficient ring `R[T]/(T²)` and `X` for the
indeterminate in the polynomial ring over that quotient.
-/

open Polynomial

noncomputable section

namespace DualCoordinates

/-- The ring of dual numbers over `R`, presented as the quotient `R[T]/(T²)`. -/
public abbrev D (R : Type*) [CommRing R] := AdjoinRoot ((X : R[X]) ^ 2)

/-- The ring homomorphism sending `r` to the class of the constant polynomial `r`. -/
public abbrev inc (R : Type*) [CommRing R] : R →+* D R := AdjoinRoot.of _

/-- The class of `T` in `R[T]/(T²)`. -/
public abbrev eps (R : Type*) [CommRing R] : D R := AdjoinRoot.root _

variable {R : Type*} [CommRing R]

private theorem scalar (x : D R) : ∃! t : R × R, x = inc R t.1 + eps R * inc R t.2 := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  have h (a b : R) : AdjoinRoot.mk (X ^ 2) q = inc R a + eps R * inc R b ↔
      q.coeff 0 = a ∧ q.coeff 1 = b := by
    unfold inc eps
    rw [← AdjoinRoot.mk_C, ← AdjoinRoot.mk_C, ← AdjoinRoot.mk_X, ← map_mul, ← map_add,
      AdjoinRoot.mk_eq_mk, X_pow_dvd_iff, Nat.forall_lt_succ_right, Nat.forall_lt_succ_right]
    simp [sub_eq_zero]
  refine ⟨(q.coeff 0, q.coeff 1), (h _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨a, b⟩ hab
  obtain ⟨ha, hb⟩ := (h a b).mp hab
  exact Prod.ext ha.symm hb.symm

private theorem coords_eq {a b c d : R}
    (h : inc R a + eps R * inc R b = inc R c + eps R * inc R d) : a = c ∧ b = d := by
  have e : (a, b) = (c, d) := (scalar _).unique rfl h
  exact Prod.mk.inj e

private theorem exists_pair (p : Polynomial (D R)) :
    ∃ a b : R[X], p = a.map (inc R) + C (eps R) * b.map (inc R) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨c, d, rfl⟩ := hq
    refine ⟨a + c, b + d, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_add, mul_add, add_add_add_comm]
  | monomial n x =>
    obtain ⟨⟨a, b⟩, hx⟩ := (scalar x).exists
    refine ⟨monomial n a, monomial n b, ?_⟩
    rw [hx, map_add, map_monomial, map_monomial, C_mul_monomial]

/-- For a commutative ring `R`, the constant classes embed `R` in `D R = R[T]/(T²)` and the
class `eps R` of `T` squares to zero. Every polynomial `p` over `D R` has a unique ordered pair
of coordinate polynomials `a, b` over `R` such that `p = a + ε b` after mapping the coefficients
into `D R`. This is equality of formal polynomials, not just equality of polynomial functions.

Source: [Hasan Al-Ezeh, Amr Ali Al-Maktry and Sophie Frisch, *Polynomial functions on rings of
dual numbers over residue class rings of the integers* (arXiv:1910.00238v4, 2021, §2,
Definition 2.4, Remark 2.5 and Lemma 2.7(1), p. 3)][alezeh2021dualnumbers] (not read; unverified).

Source: [Hasan Al-Ezeh, Amr Ali Al-Maktry and Sophie Frisch, *Polynomial functions on rings of
dual numbers over residue class rings of the integers* (Mathematica Slovaca 71 (2021), no. 5,
1063–1088, doi:10.1515/ms-2021-0039)][alezeh2021dualnumbers] (not read; unverified). -/
public theorem split (p : Polynomial (D R)) :
    Function.Injective (inc R) ∧ eps R ^ 2 = 0 ∧
      ∃! t : R[X] × R[X], p = t.1.map (inc R) + C (eps R) * t.2.map (inc R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    exact (coords_eq (congrArg (fun y => y + eps R * inc R 0) h)).1
  · unfold eps
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  obtain ⟨a, b, hab⟩ := exists_pair p
  refine ⟨(a, b), hab, ?_⟩
  rintro ⟨c, d⟩ hcd
  have h (n : ℕ) : c.coeff n = a.coeff n ∧ d.coeff n = b.coeff n := by
    have e := congrArg (fun q : Polynomial (D R) => q.coeff n) (hcd.symm.trans hab)
    simp only [coeff_add, coeff_map, coeff_C_mul] at e
    exact coords_eq e
  exact Prod.ext (by ext n; exact (h n).1) (by ext n; exact (h n).2)

end DualCoordinates
