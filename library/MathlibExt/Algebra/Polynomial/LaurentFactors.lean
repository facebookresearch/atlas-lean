/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Laurent units in reduced rational presentations

`LaurentFactors.reduced` compares a reduced polynomial fraction with a reduced fraction
evaluated at a Laurent polynomial. A single unit accounts for both changes of support.
-/

@[expose] public noncomputable section

namespace LaurentFactors

open Polynomial LaurentPolynomial

variable {K : Type*} [Field K]

/-- The inclusion of Laurent polynomials into the rational function field over `K`,
evaluating the Laurent variable at the unit `RatFunc.X` by `LaurentPolynomial.eval₂`. -/
def embed : LaurentPolynomial K →ₐ[K] RatFunc K where
  toRingHom := LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  commutes' c := LaurentPolynomial.eval₂_C _ _ c

private lemma embed_poly (P : K[X]) : embed P.toLaurent = algebraMap K[X] (RatFunc K) P := by
  change LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) P.toLaurent = _
  rw [LaurentPolynomial.eval₂_toLaurent]
  exact RatFunc.aeval_X_left_eq_algebraMap P

/-- Evaluation at the rational indeterminate is faithful on all integer exponents, by
`IsLocalization.injective_iff_map_algebraMap_eq` and `RatFunc.algebraMap_injective`. -/
theorem embed_injective : Function.Injective (embed (K := K)) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (X : K[X]))
    (embed (K := K)).toRingHom).mpr
  intro P Q
  change P.toLaurent = Q.toLaurent ↔ embed P.toLaurent = embed Q.toLaurent
  rw [embed_poly, embed_poly, Polynomial.toLaurent_inj, (RatFunc.algebraMap_injective K).eq_iff]

/-- Shifting a Laurent unit into the polynomial ring gives a divisor of a power of `X`. -/
private lemma unitForm (u : (LaurentPolynomial K)ˣ) :
    ∃ c : K, c ≠ 0 ∧ ∃ j : ℤ, (u : LaurentPolynomial K) = LaurentPolynomial.C c * T j := by
  obtain ⟨m, P, hP⟩ := exists_T_pow (u : LaurentPolynomial K)
  have hp : IsUnit (algebraMap K[X] (LaurentPolynomial K) P) := by
    rw [algebraMap_eq_toLaurent, hP]
    exact u.isUnit.mul (isUnit_T _)
  obtain ⟨n, hd⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (X : K[X])).mp hp
  obtain ⟨j, _, hj⟩ := (dvd_prime_pow Polynomial.prime_X n).mp hd
  obtain ⟨w, hw⟩ := hj.symm
  obtain ⟨c, hc, he⟩ := Polynomial.isUnit_iff.mp w.isUnit
  have factor : P = Polynomial.C c * X ^ j := by rw [he, ← hw, mul_comm]
  refine ⟨c, hc.ne_zero, (j : ℤ) - m, ?_⟩
  apply (isUnit_T (m : ℤ)).mul_right_cancel
  rw [← hP, factor, Polynomial.toLaurent_C_mul_X_pow, mul_T_assoc, sub_add_cancel]

private lemma supportCount (u : (LaurentPolynomial K)ˣ) (P : K[X]) :
    ((u : LaurentPolynomial K) * P.toLaurent).coeff.support.card = P.support.card := by
  obtain ⟨c, hc, n, he⟩ := unitForm u
  rw [he, ← single_eq_C_mul_T,
    AddMonoidAlgebra.support_coeff_single_mul_eq_image _ (fun y => by simp [hc])
      (add_right_injective n), Finset.card_image_of_injective _ (add_right_injective _),
    support_coeff_toLaurent, Finset.card_map]

/-- A nonzero polynomial `B` evaluated at a nonconstant Laurent polynomial `h` gives a
nonzero rational function under `embed`. This is `RatFunc.transcendental_of_ne_C` applied
through `embed_injective` and `Polynomial.aeval_algHom_apply`. -/
theorem denominator_ne_zero {h : LaurentPolynomial K} (hh : ¬ ∃ c, h = LaurentPolynomial.C c)
    {B : K[X]} (hb : B ≠ 0) : embed (aeval h B) ≠ 0 := by
  have hn : ¬ ∃ c, embed h = RatFunc.C c := by
    rintro ⟨c, hc⟩
    exact hh ⟨c, embed_injective (hc.trans (embed.commutes c).symm)⟩
  rw [← Polynomial.aeval_algHom_apply]
  exact fun he => hb (transcendental_iff.mp (RatFunc.transcendental_of_ne_C _ hn) B he)

/-- **Laurent units in a reduced presentation.** Let `P, Q` and `A, B` be two coprime
pairs of polynomials over a field `K`. For a Laurent polynomial `h`, suppose that
$P/Q=A(h)/B(h)$ in the rational function field, with both denominators nonzero.
Then one Laurent unit $u=cX^j$, with $c$ nonzero and $j$ an integer, satisfies
$A(h)=uP$ and $B(h)=uQ$. Each substitution has the same number of nonzero coefficients
as its corresponding polynomial, counting all integer exponents, including zero.

The common unit and the generality of arbitrary fields and possibly constant functions
are derived here. For nonconstant `h`, `denominator_ne_zero` gives the second denominator
condition from `B ≠ 0`.

Source: [C. Fuchs and U. Zannier, *Composite rational functions expressible with few terms*
(notation, p. 176, and §5.1, p. 198, the two unit factors and term
counts)][fuchs2012composite] (not read; unverified). -/
theorem reduced (P Q A B : K[X]) (h : LaurentPolynomial K)
    (pq : IsCoprime P Q) (ab : IsCoprime A B) (q : Q ≠ 0) (b : embed (aeval h B) ≠ 0)
    (eq : algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q =
      embed (aeval h A) / embed (aeval h B)) :
    ∃ u : (LaurentPolynomial K)ˣ,
      (∃ c : K, c ≠ 0 ∧ ∃ j : ℤ, (u : LaurentPolynomial K) = LaurentPolynomial.C c * T j) ∧
      aeval h A = (u : LaurentPolynomial K) * P.toLaurent ∧
      aeval h B = (u : LaurentPolynomial K) * Q.toLaurent ∧
      (aeval h A).coeff.support.card = P.support.card ∧
      (aeval h B).coeff.support.card = Q.support.card := by
  have cross : P.toLaurent * aeval h B = aeval h A * Q.toLaurent := by
    apply embed_injective
    rw [map_mul, map_mul, embed_poly, embed_poly]
    exact (div_eq_div_iff (RatFunc.algebraMap_ne_zero q) b).mp eq
  have hd : Q.toLaurent ∣ P.toLaurent * aeval h B := by rw [cross]; exact dvd_mul_left _ _
  obtain ⟨s, hs⟩ := (pq.map Polynomial.toLaurent).symm.dvd_of_dvd_mul_left hd
  have ha : aeval h A = s * P.toLaurent := by
    apply mul_right_cancel₀ (Polynomial.toLaurent_ne_zero.mpr q)
    rw [← cross, hs, ← mul_assoc, mul_comm _ s, mul_assoc s]
  have hb : aeval h B = s * Q.toLaurent := hs.trans (mul_comm _ _)
  have hu : IsUnit s := (ab.map (aeval h).toRingHom).isUnit_of_dvd' ⟨_, ha⟩ ⟨_, hb⟩
  refine ⟨hu.unit, unitForm _, ha, hb, ?_, ?_⟩
  · rw [ha]
    exact supportCount hu.unit P
  · rw [hb]
    exact supportCount hu.unit Q

end LaurentFactors
