/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import MathlibExt.NumberTheory.DirichletCharacter.Quadratic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import MathlibExt.NumberTheory.DirichletCharacter.QuadraticDirichletCharacter
import MathlibExt.NumberTheory.NumberField.DedekindZetaNeZero
import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition

/-!
# Dedekind zeta of a quadratic field

Regroup the Euler product over prime ideals by residue characteristic. Splitting,
ramification and inertia give the three possible local factors.

## References

* C. L. Siegel, *Lectures on Advanced Analytic Number Theory*, Tata Institute of
  Fundamental Research Lectures on Mathematics 23 (1961), Chapter 2, §1, pp. 52–53, (63).
-/

namespace NumberField

open MetaMathlibExt

variable {K : Type*} [Field K] [NumberField K]

private abbrev PrimeIdeal (K : Type*) [Field K] [NumberField K] := {I : Ideal (𝓞 K) // Prime I}

private noncomputable def below (P : PrimeIdeal K) : Nat.Primes := by
  have : P.1.IsMaximal := (Ideal.isPrime_of_prime P.2).isMaximal P.2.ne_zero
  have : Nontrivial ((𝓞 K) ⧸ P.1) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.isPrime_of_prime P.2).ne_top
  refine ⟨ringChar ((𝓞 K) ⧸ P.1), ?_⟩
  obtain ⟨p, _, _, hpP, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.1
  rw [CharP.ringChar_of_prime_eq_zero hp (by simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hpP))]
  exact hp

private lemma below_eq_iff (P : PrimeIdeal K) (p : Nat.Primes) :
    below P = p ↔ P.1 ∣ Ideal.span {(p.1 : 𝓞 K)} := by
  rcases p with ⟨p, hp⟩
  have : Nontrivial ((𝓞 K) ⧸ P.1) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.isPrime_of_prime P.2).ne_top
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
    map_natCast]
  constructor
  · intro h
    have he : ringChar ((𝓞 K) ⧸ P.1) = p := congrArg Subtype.val h
    change (p : (𝓞 K) ⧸ P.1) = 0
    rw [← he]
    exact CharP.cast_eq_zero _ _
  · intro h
    exact Subtype.ext (CharP.ringChar_of_prime_eq_zero hp h)

private abbrev Fiber (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  {P : PrimeIdeal K // below P = p}

private noncomputable abbrev localFactor (s : ℂ) (P : PrimeIdeal K) : ℂ :=
  (1 - (P.1.absNorm : ℂ) ^ (-s))⁻¹

private lemma prime_of_norm {I : Ideal (𝓞 K)} (hi : I.IsPrime) {n : ℕ}
    (hn : n ≠ 0) (h : I.absNorm = n) : Prime I :=
  Ideal.prime_of_isPrime (fun hbot => hn (by simpa [hbot] using h.symm)) hi

private lemma fiber_single {p : Nat.Primes} (P : PrimeIdeal K)
    (h : ∀ Q : PrimeIdeal K, Q.1 ∣ Ideal.span {(p.1 : 𝓞 K)} ↔ Q = P) (s : ℂ) :
    HasProd (fun Q : Fiber K p => localFactor s Q.1) (localFactor s P) := by
  classical
  let A : Fiber K p := ⟨P, (below_eq_iff P p).2 ((h P).2 rfl)⟩
  have hu (Q : Fiber K p) : Q = A := Subtype.ext ((h Q.1).1 ((below_eq_iff _ _).1 Q.2))
  simpa [A] using (hasProd_prod_of_ne_finset_one (s := {A}) (f := fun Q : Fiber K p =>
    localFactor s Q.1) (fun Q hQ => (hQ (by simp [hu Q])).elim))

private lemma fiber_pair {p : Nat.Primes} (P Q : PrimeIdeal K) (hne : P ≠ Q)
    (h : ∀ U : PrimeIdeal K, U.1 ∣ Ideal.span {(p.1 : 𝓞 K)} ↔ U = P ∨ U = Q) (s : ℂ) :
    HasProd (fun U : Fiber K p => localFactor s U.1) (localFactor s P * localFactor s Q) := by
  classical
  let A : Fiber K p := ⟨P, (below_eq_iff P p).2 ((h P).2 (.inl rfl))⟩
  let B : Fiber K p := ⟨Q, (below_eq_iff Q p).2 ((h Q).2 (.inr rfl))⟩
  have hAB : A ≠ B := fun e => hne (congrArg Subtype.val e)
  have hu (U : Fiber K p) : U = A ∨ U = B :=
    ((h U.1).1 ((below_eq_iff _ _).1 U.2)).imp Subtype.ext Subtype.ext
  have hprod := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional _) (s := {A, B})
    (f := fun U : Fiber K p => localFactor s U.1) (fun U hn => (hn (by simpa using hu U)).elim)
  simpa [hAB, A, B, localFactor, mul_comm] using hprod

private lemma prime_dvd_iff_eq (P Q : PrimeIdeal K) : P.1 ∣ Q.1 ↔ P = Q :=
  ⟨fun h => Subtype.ext (associated_iff_eq.mp (P.2.associated_of_dvd Q.2 h)),
    fun h => h ▸ dvd_refl _⟩

private lemma local_product (hK : Module.finrank ℚ K = 2) (p : Nat.Primes) (s : ℂ) :
    HasProd (fun Q : Fiber K p => localFactor s Q.1)
      ((1 - (p : ℂ) ^ (-s))⁻¹ * (1 - (kroneckerSym (discr K) p : ℂ) * (p : ℂ) ^ (-s))⁻¹) := by
  classical
  obtain ⟨hr, hspl, hi⟩ := primeDecomposition_kroneckerSym_discr hK p.2
  have ht := quadraticSplittingSign_eq_one_or K p
  rw [quadraticSplittingSign_eq_kroneckerSym_discr hK p.2] at ht
  rcases ht with h | h | h
  · obtain ⟨P, Q, hPQ, hP, hQ, he, hnP, hnQ, _⟩ := hspl h
    let A : PrimeIdeal K := ⟨P, prime_of_norm hP p.2.ne_zero hnP⟩
    let B : PrimeIdeal K := ⟨Q, prime_of_norm hQ p.2.ne_zero hnQ⟩
    have hp := fiber_pair (p := p) A B (fun e => hPQ (congrArg Subtype.val e)) (fun U => by
      rw [he, U.2.dvd_mul, ← prime_dvd_iff_eq, ← prime_dvd_iff_eq]) s
    simpa [A, B, localFactor, hnP, hnQ, h] using hp
  · obtain ⟨hP, hnP⟩ := hi h
    let P : PrimeIdeal K :=
      ⟨Ideal.span {(p.1 : 𝓞 K)}, prime_of_norm hP (pow_ne_zero _ p.2.ne_zero) hnP⟩
    have hp := fiber_single (p := p) P (fun U => prime_dvd_iff_eq U P) s
    have hsq : ((p.1 ^ 2 : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ 2 := by
      rw [sq, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, sq]
    convert hp using 1
    simp only [P, localFactor, hnP, hsq, h, Int.cast_neg, Int.cast_one, neg_one_mul,
      sub_neg_eq_add, ← mul_inv_rev]
    congr 1
    ring
  · obtain ⟨P, hP, he, hnP⟩ := hr h
    let A : PrimeIdeal K := ⟨P, prime_of_norm hP p.2.ne_zero hnP⟩
    have hp := fiber_single (p := p) A (fun U => by
      rw [he, ← prime_dvd_iff_eq]
      exact ⟨U.2.dvd_of_dvd_pow, fun e => e.trans (dvd_pow_self _ (by decide))⟩) s
    simpa [A, localFactor, hnP, h] using hp

/-- **Dedekind zeta function of a quadratic field.** Let $K$ be a quadratic number field of
field discriminant $D$. For $\Re(s)>1$, its Dedekind zeta function is
$\zeta_K(s)=\zeta(s)L(s,\chi_D)$, where $\zeta$ is the Riemann zeta function and
$L(s,\chi_D)=\sum_{n\ge1}(D/n)n^{-s}$ uses the Kronecker symbol.
Source: C. L. Siegel, *Lectures on Advanced Analytic Number Theory*, Chapter 2, §1, p. 53,
equation (63). -/
public theorem dedekindZeta_eq_riemannZeta_mul_quadraticLSeries (hK : Module.finrank ℚ K = 2)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * LSeries (fun n => (kroneckerSym (discr K) n : ℂ)) s := by
  let e := Equiv.sigmaFiberEquiv (@below K _ _)
  have hg := e.hasProd_iff.2 (dedekindZeta_eulerProduct_hasProd K hs)
  have hl := hg.sigma (fun p => local_product hK p s)
  obtain ⟨χ, hχ, _⟩ := quadraticDirichletCharacter (discr K) (isFundamentalDiscriminant_discr hK)
  let χ' := χ.ringHomComp (Int.castRingHom ℂ)
  have hc (n : ℕ) : χ' n = (kroneckerSym (discr K) n : ℂ) := by simp [χ', hχ]
  have hr := (riemannZeta_eulerProduct_hasProd hs).mul
    (DirichletCharacter.LSeries_eulerProduct_hasProd χ' hs)
  simp only [hc] at hr
  exact hl.unique hr

end NumberField
