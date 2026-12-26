/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# Absolute irreducibility of the Hermitian equation

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercises 5.22 and 5.23(2), pp. 110–111, ask for the
criterion and for irreducibility over the field of $p^2$ elements for prime exponent $p$.
Absolute irreducibility over arbitrary fields for all integer exponents at least two is proved
here.
-/

namespace MathlibExt.Combinatorics.Coding.HermitianCurve

open Polynomial

/-- **Hermitian plane polynomial.** For a field $K$ and a natural exponent $q$, let
$H_q(X,Y)=Y^q+Y-X^{q+1}$, with $X$ the variable of index zero and $Y$ of index one.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.23, equation (5.5), p. 111 (the source uses prime
exponent $p$ over the field with $p^2$ elements). -/
@[expose] public noncomputable def equation (K : Type*) [Field K] (q : ℕ) :
    MvPolynomial (Fin 2) K :=
  MvPolynomial.X 1 ^ q + MvPolynomial.X 1 - MvPolynomial.X 0 ^ (q + 1)

/-- **The constant coefficient has a simple factor.** For every field $K$ and natural $q≥2$,
$Y$ divides $Y^q+Y$ in $K[Y]$, but $Y^2$ does not. Its multiplicity as a factor is one.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercises 5.22 and 5.23(2), pp. 110–111 (constant-term
condition for the proposed Eisenstein argument). -/
public theorem variable_multiplicity (K : Type*) [Field K] {q : ℕ} (hq : 2 ≤ q) :
    (X ∣ (X ^ q + X : K[X])) ∧ ¬(X ^ 2 ∣ (X ^ q + X : K[X])) ∧
      multiplicity (X : K[X]) (X ^ q + X) = 1 := by
  have hd : X ∣ (X ^ q + X : K[X]) := dvd_add (dvd_pow_self _ (by omega)) dvd_rfl
  have hn : ¬X ^ 2 ∣ (X ^ q + X : K[X]) := by
    intro he
    have hh := X_pow_dvd_iff.mp he 1 (by decide)
    simp [coeff_X_pow, show 1 ≠ q by omega] at hh
  exact ⟨hd, hn, multiplicity_eq_of_dvd_of_not_dvd (by simpa using hd) hn⟩

private noncomputable abbrev monicForm (K : Type*) [Field K] (q : ℕ) : K[X][X] :=
  X ^ (q + 1) - C ((X : K[X]) ^ q + X)

private lemma eisenstein (K : Type*) [Field K] {q : ℕ} (hq : 2 ≤ q) :
    (monicForm K q).IsEisensteinAt (Ideal.span {(X : K[X])}) := by
  let I := Ideal.span {(X : K[X])}
  have hI : I.IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  have hm : (monicForm K q).Monic := monic_X_pow_sub_C _ (by omega)
  have hd : (monicForm K q).natDegree = q + 1 := natDegree_X_pow_sub_C _
  obtain ⟨hY, hYY, _⟩ := variable_multiplicity K hq
  apply hm.isEisensteinAt_of_mem_of_notMem hI.ne_top
  · intro i hi
    rw [hd] at hi
    by_cases h : i = 0
    · subst i
      simpa only [monicForm, coeff_sub, coeff_X_pow, ite_eq_right (by omega : 0 ≠ q + 1),
        coeff_C_zero, zero_sub, Ideal.neg_mem_iff, I, Ideal.mem_span_singleton] using hY
    · simp only [monicForm, coeff_sub, coeff_X_pow, ite_eq_right hi.ne, coeff_C, ite_eq_right h,
        sub_zero, Submodule.zero_mem]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simpa only [monicForm, coeff_sub, coeff_X_pow, ite_eq_right (by omega : 0 ≠ q + 1),
      coeff_C_zero, zero_sub, dvd_neg] using hYY

/-- **Hermitian irreducibility in polynomial and rational-function coefficients.** For every
field $K$ and natural $q≥2$, the polynomial $Y^q+Y-X^{q+1}$ in the variable $X$ is
irreducible both over the ring $K[Y]$ and over its fraction field $K(Y)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercises 5.22 and 5.23(2), pp. 110–111, ask about
polynomial-ring irreducibility in the finite-field setting. Here Eisenstein gives
irreducibility for any field and exponent at least two, and the fraction-field conclusion
follows by Gauss’s lemma. -/
public theorem irreducible_in_X (K : Type*) [Field K] {q : ℕ} (hq : 2 ≤ q) :
    let H : K[X][X] := C ((X : K[X]) ^ q + X) - X ^ (q + 1)
    Irreducible H ∧ Irreducible (H.map (algebraMap K[X] (RatFunc K))) := by
  intro H
  have hm : (monicForm K q).Monic := monic_X_pow_sub_C _ (by omega)
  have hi := (eisenstein K hq).irreducible ((Ideal.span_singleton_prime X_ne_zero).mpr prime_X)
    hm.isPrimitive (by rw [natDegree_X_pow_sub_C]; omega)
  have hf := (hm.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp hi
  have he : H = -monicForm K q := (neg_sub ..).symm
  rw [he, Polynomial.map_neg]
  exact ⟨(Associated.refl _).neg_left.irreducible_iff.mpr hi,
    (Associated.refl _).neg_left.irreducible_iff.mpr hf⟩

/-- **Geometric irreducibility of the Hermitian equation.** For a field $K$ and any natural
$q≥2$, $H_q=Y^q+Y-X^{q+1}$ is irreducible in the bivariate ring $K[X,Y]$. This holds without
assuming that $q$ is the characteristic or a prime power.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.23(2), p. 111, with the criterion in Exercise
5.22, p. 110 (prime exponent over the quadratic finite field in the source). -/
public theorem irreducible_equation (K : Type*) [Field K] {q : ℕ} (hq : 2 ≤ q) :
    Irreducible (equation K q) := by
  let e := MvPolynomial.finSuccEquiv K 1
  let e' := Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv
  apply (MulEquiv.irreducible_iff e).mp
  apply (MulEquiv.irreducible_iff e').mp
  have hx : e (MvPolynomial.X 0) = X := MvPolynomial.finSuccEquiv_X_zero
  have hy : e (MvPolynomial.X 1) = C (MvPolynomial.X 0) :=
    MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
  have hY : e' (C (MvPolynomial.X 0)) = C X := by
    simp only [e', mapEquiv_apply, map_C, RingEquiv.coe_toRingHom]
    congr 1
    change MvPolynomial.uniqueAlgEquiv K (Fin 1) (MvPolynomial.X 0) = X
    rw [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X]
  have hX : e' X = X := map_X _
  simpa only [equation, map_sub, map_add, map_pow, hx, hy, hX, hY, C_add, C_pow] using
    (irreducible_in_X K hq).1

/-- **Irreducibility after scalar extension.** For every field extension $L/K$ and natural
$q≥2$, extending all coefficients of $Y^q+Y-X^{q+1}$ from $K$ to $L$ leaves it irreducible.
In particular one can take $L$ to be an algebraic closure of $K$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.23(2), p. 111 (scalar-extension strengthening of
the stated irreducibility). -/
public theorem irreducible_baseChange (K L : Type*) [Field K] [Field L] [Algebra K L]
    {q : ℕ} (hq : 2 ≤ q) : Irreducible (MvPolynomial.map (algebraMap K L) (equation K q)) := by
  simpa only [equation, map_sub, map_add, map_pow, MvPolynomial.map_X] using
    irreducible_equation L hq

/-- **The partial derivative in the second coordinate is one.** Suppose $K$ has field
characteristic $p$ and the exponent $q$ is a natural multiple of $p$. The $Y$-partial of
$Y^q+Y-X^{q+1}$ is identically one, hence never vanishes at an affine point.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.23, equation (5.5), p. 111, specifies the equation
with prime exponent over the quadratic finite field. The formal derivative identity when the
characteristic divides the exponent is derived here; it is not requested by part (2). -/
public theorem pderiv_Y_eq_one (K : Type*) [Field K] {p q : ℕ} [CharP K p] (h : p ∣ q) :
    MvPolynomial.pderiv (1 : Fin 2) (equation K q) = 1 := by
  simp only [equation, map_sub, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, sub_zero, mul_one,
    (CharP.cast_eq_zero_iff (MvPolynomial (Fin 2) K) p q).mpr h, zero_mul, zero_add]

end MathlibExt.Combinatorics.Coding.HermitianCurve
