/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Data.Nat.Nth
public import MathlibExt.NumberTheory.Schatunowsky
public import MathlibExt.NumberTheory.SchatunowskyGaussian
public import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadratic
public import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadraticExistsQuadPrimeNormPowLtQuadPrimorialNorm
public import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.Discriminant

/-!
# Explicit primorial thresholds for the Gaussian integers

This module proves `MetaMathlibExt.gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm`.

The ring of integers of a number field of discriminant `-4` is identified with
`QuadraticAlgebra ℤ (-1) 0`. Its nonzero prime ideals then have norm `2`, a prime `p ≡ 1 (mod 4)`
(two ideals for each such `p`) or `p ^ 2` for a prime `p ≡ 3 (mod 4)`. The thresholds for `n ≤ 12`
follow from the first thirteen prime norms. For `n ≥ 13` the next prime norm is at most `q ^ 2`,
where `q` is the least prime not lying under the first `n` norms, and a Bertrand-postulate
estimate for primorials finishes the proof.
-/

open NumberField

namespace MetaMathlibExt

@[expose] public section

section Helpers

private lemma degree_eq_two_of_discr_neg_four {K : Type*} [Field K] [NumberField K]
    (hK : discr K = -4) : Module.finrank ℚ K = 2 := by
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hne : Module.finrank ℚ K ≠ 1 := by
    intro h
    obtain ⟨e⟩ := Module.nonempty_algEquiv_iff_finrank_eq_one.mpr h
    have he := discr_eq_discr_of_algEquiv ℚ e
    rw [discr_rat, hK] at he
    norm_num at he
  have htwo : 2 ≤ Module.finrank ℚ K := by omega
  by_contra h
  have hthree : 3 ≤ Module.finrank ℚ K := by omega
  have hbound := abs_discr_ge (K := K) (by omega : 1 < Module.finrank ℚ K)
  have hnum : (4 : ℝ) < (4 / 9) * (3 * Real.pi / 4) ^ 3 := by
    calc
      (4 : ℝ) < (4 / 9) * (9 / 4) ^ 3 := by norm_num
      _ ≤ (4 / 9) * (3 * Real.pi / 4) ^ 3 := by
        gcongr
        linarith [Real.pi_gt_three]
  have hmono : (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ 3 ≤
      (4 / 9) * (3 * Real.pi / 4) ^ Module.finrank ℚ K := by
    gcongr
    · linarith [Real.pi_gt_three]
  rw [hK] at hbound
  norm_num at hbound
  linarith

private lemma qa_trace_eq {a b : ℤ} (z : QuadraticAlgebra ℤ a b) :
    Algebra.trace ℤ (QuadraticAlgebra ℤ a b) z = 2 * z.re + b * z.im := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis a b), Matrix.trace_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis_repr_apply]
  ring

private lemma qa_discr_eq (a b : ℤ) :
    Algebra.discr ℤ (QuadraticAlgebra.basis a b) = b ^ 2 + 4 * a := by
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, qa_trace_eq,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  ring

private lemma qa_norm_eq {a b : ℤ} (z : QuadraticAlgebra ℤ a b) :
    Algebra.norm ℤ z = z.norm := by
  rw [Algebra.norm_apply, ← QuadraticAlgebra.det_toLinearMap_eq_norm]
  rfl

/-- A number field of discriminant `-4` has ring of integers `ℤ[i]`. -/
lemma nonempty_gaussianAlgEquiv_of_discr {K : Type*} [Field K] [NumberField K] (hK : discr K = -4) :
    Nonempty (QuadraticAlgebra ℤ (-1) 0 ≃ₐ[ℤ] 𝓞 K) := by
  have hdeg := degree_eq_two_of_discr_neg_four hK
  have : Algebra.IsQuadraticExtension ℤ (𝓞 K) :=
    { finrank_eq_two' := by rw [RingOfIntegers.rank, hdeg] }
  obtain ⟨a, b, ⟨φ⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := ℤ) (A := 𝓞 K)
  have hd : discr K = Algebra.discr ℤ (QuadraticAlgebra.basis a b) := by
    rw [← NumberField.discr_eq_discr K ((QuadraticAlgebra.basis a b).map φ.symm.toLinearEquiv)]
    have : ⇑((QuadraticAlgebra.basis a b).map φ.symm.toLinearEquiv) =
        φ.symm ∘ ⇑(QuadraticAlgebra.basis a b) := by
      ext i
      simp
    rw [this, Algebra.discr_eq_discr_of_algEquiv _ φ.symm]
  rw [hK, qa_discr_eq] at hd
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' b
  · have ha : a = -1 - k ^ 2 := by linarith
    subst ha
    exact ⟨(QuadraticAlgebra.changeGeneratorEquiv (-1 - k ^ 2) (2 * k) 1 (-k)
      (by push_cast; ring) (by push_cast; ring)).trans φ.symm⟩
  · exfalso
    have h4 : 4 * (k ^ 2 + k + a + 1) = -1 := by linarith
    generalize k ^ 2 + k + a + 1 = t at h4
    omega

local notation "𝔾" => QuadraticAlgebra ℤ (-1) 0

private lemma gauss_mk_mul_conj (x y : ℤ) :
    (⟨x, y⟩ : 𝔾) * ⟨x, -y⟩ = ((x ^ 2 + y ^ 2 : ℤ) : 𝔾) := by
  ext
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, Int.cast_id]
    ring
  · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast]
    ring

private lemma gauss_norm_mk (x y : ℤ) : (⟨x, y⟩ : 𝔾).norm = x ^ 2 + y ^ 2 := by
  simp [QuadraticAlgebra.norm_def]
  ring

private lemma absNorm_span_gauss {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K)
    (z : 𝔾) : Ideal.absNorm (Ideal.span {ψ z}) = z.norm.natAbs := by
  rw [Ideal.absNorm_span_singleton, Algebra.norm_eq_of_algEquiv, qa_norm_eq]

/-- In Gaussian coordinates, the principal ideal norm is the sum of two squares. -/
lemma absNorm_span_gauss_mk {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K)
    (x y : ℤ) : Ideal.absNorm (Ideal.span {ψ ⟨x, y⟩}) = (x ^ 2 + y ^ 2).natAbs := by
  rw [absNorm_span_gauss, gauss_norm_mk]

private lemma absNorm_span_natCast {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K)
    (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 K)}) = n ^ 2 := by
  have h : (n : 𝓞 K) = ψ (n : 𝔾) := (map_natCast ψ n).symm
  rw [h, absNorm_span_gauss, QuadraticAlgebra.norm_natCast]
  simp

private lemma gauss_omega_sq {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K) :
    ψ QuadraticAlgebra.omega ^ 2 = -1 := by
  rw [← map_pow, sq, QuadraticAlgebra.omega_mul_omega_eq_mk]
  have : (⟨-1, 0⟩ : 𝔾) = -1 := by
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  rw [this, map_neg, map_one]

private lemma absNorm_dvd_sq_of_mem {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K)
    {p : ℕ} {P : Ideal (𝓞 K)} (hpP : (p : 𝓞 K) ∈ P) : Ideal.absNorm P ∣ p ^ 2 := by
  rw [← absNorm_span_natCast ψ p]
  exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hpP)

private lemma exists_prime_natCast_mem {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ P := by
  have key : ∀ N : ℕ, N ≠ 0 → (N : 𝓞 K) ∈ P → ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ P := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN hmem
      by_cases h1 : N = 1
      · subst h1
        exact absurd (P.eq_top_iff_one.mpr (by simpa using hmem)) hP.ne_top
      have hmin := Nat.minFac_prime h1
      obtain ⟨c, hc⟩ := Nat.minFac_dvd N
      have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact hN hc
      rw [hc, Nat.cast_mul] at hmem
      rcases hP.mem_or_mem hmem with h | h
      · exact ⟨_, hmin, h⟩
      · refine ih c ?_ hc0 h
        have := hmin.two_le
        rw [hc]
        nlinarith [Nat.pos_of_ne_zero hc0]
  refine key (Ideal.absNorm P) ?_ (Ideal.absNorm_mem P)
  rwa [ne_eq, Ideal.absNorm_eq_zero_iff]

private lemma absNorm_ne_of_mod_four_eq_three {K : Type*} [Field K] [NumberField K]
    (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K) {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) {P : Ideal (𝓞 K)}
    (hP : P.IsMaximal) (hpP : (p : 𝓞 K) ∈ P) : Ideal.absNorm P ≠ p := by
  intro hN
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have hcard : Nat.card (𝓞 K ⧸ P) = p := by
    rw [← hN, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  have hq : Fintype.card (𝓞 K ⧸ P) = p := by rw [← Nat.card_eq_fintype_card, hcard]
  set x := Ideal.Quotient.mk P (ψ QuadraticAlgebra.omega) with hxdef
  have hx2 : x ^ 2 = -1 := by
    rw [hxdef, ← map_pow, gauss_omega_sq, map_neg, map_one]
  have hpow : x ^ p = x := by
    rw [← hq]
    exact FiniteField.pow_card x
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 3 := ⟨p / 4, by omega⟩
  have hx4 : x ^ 4 = 1 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]
    ring
  have hneg : x ^ p = -x := by
    rw [hm, pow_add, pow_mul, hx4, one_pow, one_mul, pow_succ, hx2]
    ring
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at hx2
    simp at hx2
  have h2x : (2 : 𝓞 K ⧸ P) * x = 0 := by linear_combination hneg - hpow
  have h2 : (2 : 𝓞 K ⧸ P) = 0 := (mul_eq_zero.mp h2x).resolve_right hx0
  have h2P : (2 : 𝓞 K) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
    exact h2
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one]
  have : (1 : 𝓞 K) = ((2 * m + 2 : ℕ) : 𝓞 K) * 2 - p := by
    rw [hm]
    push_cast
    ring
  rw [this]
  exact P.sub_mem (P.mul_mem_left _ h2P) hpP

/-- The norm of the Gaussian primes above a rational prime `p`. -/
private def gSigma (p : ℕ) : ℕ := if p % 4 = 3 then p ^ 2 else p

/-- The product of the norms of the Gaussian prime ideals above a rational prime `p`. -/
private def gWeight (p : ℕ) : ℕ := if p = 2 then 2 else p ^ 2

private lemma le_gSigma (p : ℕ) : p ≤ gSigma p := by
  unfold gSigma
  split_ifs
  · nlinarith
  · exact le_rfl

private lemma gSigma_le_sq (p : ℕ) : gSigma p ≤ p ^ 2 := by
  unfold gSigma
  split_ifs
  · exact le_rfl
  · nlinarith

private lemma gSigma_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : gSigma p = gSigma q) :
    p = q := by
  unfold gSigma at h
  split_ifs at h with h1 h2 h2
  · exact Nat.pow_left_injective two_ne_zero h
  · exact absurd (h ▸ hq) (Nat.Prime.not_prime_pow le_rfl)
  · exact absurd (h ▸ hp) (Nat.Prime.not_prime_pow le_rfl)
  · exact h

private lemma absNorm_dvd_two {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h2 : ((2 : ℕ) : 𝓞 K) ∈ P) : Ideal.absNorm P ∣ 2 := by
  have hsq : (⟨1, 1⟩ : 𝔾) * ⟨1, 1⟩ = ((2 : ℕ) : 𝔾) * QuadraticAlgebra.omega := by
    ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  have hmem : ψ ⟨1, 1⟩ * ψ ⟨1, 1⟩ ∈ P := by
    rw [← map_mul, hsq, map_mul, map_natCast]
    exact P.mul_mem_right _ h2
  have h1 : ψ ⟨1, 1⟩ ∈ P := (hP.mem_or_mem hmem).elim id id
  have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr h1)
  rwa [absNorm_span_gauss_mk] at this

private lemma gauss_mul_conj_eq {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K)
    {p x y : ℕ} (hxy : x ^ 2 + y ^ 2 = p) :
    ψ ⟨x, y⟩ * ψ ⟨x, -y⟩ = (p : 𝓞 K) := by
  rw [← map_mul, gauss_mk_mul_conj, map_intCast]
  exact_mod_cast hxy

private lemma absNorm_dvd_of_mod_four_eq_one {K : Type*} [Field K] [NumberField K]
    (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K) {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) {P : Ideal (𝓞 K)}
    (hP : P.IsPrime) (hpP : (p : 𝓞 K) ∈ P) : Ideal.absNorm P ∣ p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  rw [← gauss_mul_conj_eq ψ hxy] at hpP
  have hz1 : ((x : ℤ) ^ 2 + (y : ℤ) ^ 2).natAbs = p := by
    rw [show (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (p : ℤ) by exact_mod_cast hxy]
    simp
  have hz2 : ((x : ℤ) ^ 2 + (-(y : ℤ)) ^ 2).natAbs = p := by
    rw [neg_sq]
    exact hz1
  rcases hP.mem_or_mem hpP with h | h
  · have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr h)
    rwa [absNorm_span_gauss_mk, hz1] at this
  · have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr h)
    rwa [absNorm_span_gauss_mk, hz2] at this

/-- Every nonzero prime ideal of `ℤ[i]` has norm `2`, a prime `p ≡ 1 (mod 4)`, or the square of a
prime `p ≡ 3 (mod 4)`. -/
private lemma absNorm_eq_gSigma {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ Ideal.absNorm P = gSigma p := by
  obtain ⟨p, hp, hpP⟩ := exists_prime_natCast_mem hP hP0
  have hmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
  obtain ⟨k, hk, hkN⟩ := (Nat.dvd_prime_pow hp).1 (absNorm_dvd_sq_of_mem ψ hpP)
  have hne1 : Ideal.absNorm P ≠ 1 := fun h => hP.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  refine ⟨p, hp, ?_⟩
  have hp2 := hp.two_le
  interval_cases k
  · exact absurd (by simpa using hkN) hne1
  · rw [pow_one] at hkN
    have h3 : p % 4 ≠ 3 := fun h3 => absNorm_ne_of_mod_four_eq_three ψ hp h3 hmax hpP hkN
    simp [gSigma, h3, hkN]
  · have h3 : p % 4 = 3 := by
      by_contra h3
      rcases hp.eq_two_or_odd with rfl | hodd
      · have := absNorm_dvd_two ψ hP hpP
        rw [hkN] at this
        norm_num at this
      · have h1 : p % 4 = 1 := by omega
        have := absNorm_dvd_of_mod_four_eq_one ψ hp h1 hP hpP
        rw [hkN] at this
        exact absurd (Nat.le_of_dvd hp.pos this) (by nlinarith)
    simp [gSigma, h3, hkN]

private lemma isPrime_of_absNorm_prime {K : Type*} [Field K] [NumberField K] {P : Ideal (𝓞 K)}
    {q : ℕ} (hq : q.Prime) (h : Ideal.absNorm P = q) : P.IsPrime ∧ P ≠ ⊥ := by
  refine ⟨Ideal.isPrime_of_irreducible_absNorm (by rw [h]; exact hq), ?_⟩
  rw [ne_eq, ← Ideal.absNorm_eq_zero_iff, h]
  exact hq.ne_zero

/-- Above each rational prime `u` there is a finite set of nonzero prime ideals of norm `gSigma u`
whose norms multiply to `gWeight u`. -/
private lemma exists_ideals_of_prime {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K)
    {u : ℕ} (hu : u.Prime) :
    ∃ I : Finset (Ideal (𝓞 K)), (∀ P ∈ I, P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = gSigma u) ∧
      ∏ P ∈ I, Ideal.absNorm P = gWeight u := by
  classical
  by_cases hu2 : u = 2
  · subst hu2
    have hN : Ideal.absNorm (Ideal.span {ψ ⟨1, 1⟩}) = 2 := by
      rw [absNorm_span_gauss_mk]
      rfl
    obtain ⟨h1, h2⟩ := isPrime_of_absNorm_prime Nat.prime_two hN
    refine ⟨{Ideal.span {ψ ⟨1, 1⟩}}, ?_, ?_⟩
    · intro P hP
      rw [Finset.mem_singleton] at hP
      subst hP
      exact ⟨h1, h2, by rw [hN]; rfl⟩
    · rw [Finset.prod_singleton, hN]
      rfl
  have hodd := hu.eq_two_or_odd.resolve_left hu2
  have hu3 : 3 ≤ u := by have := hu.two_le; omega
  rcases (by omega : u % 4 = 1 ∨ u % 4 = 3) with h1 | h3
  · have : Fact u.Prime := ⟨hu⟩
    obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := u) (by omega)
    have hN1 : Ideal.absNorm (Ideal.span {ψ ⟨x, y⟩}) = u := by
      rw [absNorm_span_gauss_mk,
        show (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (u : ℤ) by exact_mod_cast hxy]
      simp
    have hN2 : Ideal.absNorm (Ideal.span {ψ ⟨x, -y⟩}) = u := by
      rw [absNorm_span_gauss_mk, neg_sq,
        show (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (u : ℤ) by exact_mod_cast hxy]
      simp
    obtain ⟨hP1, hP10⟩ := isPrime_of_absNorm_prime hu hN1
    obtain ⟨hP2, hP20⟩ := isPrime_of_absNorm_prime hu hN2
    have hx0 : x ≠ 0 := by
      rintro rfl
      have hdvd : y ∣ u := ⟨y, by rw [← hxy]; ring⟩
      rcases hu.eq_one_or_self_of_dvd y hdvd with hy | hy
      · subst hy
        omega
      · subst hy
        nlinarith
    have hy0 : y ≠ 0 := by
      rintro rfl
      have hdvd : x ∣ u := ⟨x, by rw [← hxy]; ring⟩
      rcases hu.eq_one_or_self_of_dvd x hdvd with hx | hx
      · subst hx
        omega
      · subst hx
        nlinarith
    have hxu : x < u := by
      have : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hy0)
      nlinarith
    have hne : Ideal.span {ψ ⟨x, y⟩} ≠ Ideal.span {ψ ⟨x, -y⟩} := by
      intro heq
      have hm1 : ψ ⟨x, y⟩ ∈ Ideal.span {ψ ⟨x, -y⟩} := heq ▸ Ideal.mem_span_singleton_self _
      have hm2 : ψ ⟨x, -y⟩ ∈ Ideal.span {ψ ⟨x, -y⟩} := Ideal.mem_span_singleton_self _
      have hsum : ψ ⟨x, y⟩ + ψ ⟨x, -y⟩ = ((2 * x : ℕ) : 𝓞 K) := by
        rw [← map_add, ← map_natCast ψ]
        congr 1
        ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
          QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
        ring
      have h2x : ((2 * x : ℕ) : 𝓞 K) ∈ Ideal.span {ψ ⟨x, -y⟩} := hsum ▸ Ideal.add_mem _ hm1 hm2
      have hu' : (u : 𝓞 K) ∈ Ideal.span {ψ ⟨x, -y⟩} := by
        rw [← gauss_mul_conj_eq ψ hxy]
        exact Ideal.mul_mem_left _ _ hm2
      have hcop : Nat.Coprime (2 * x) u := by
        refine Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩
        · exact (Nat.coprime_primes Nat.prime_two hu).mpr (by omega)
        · rw [Nat.coprime_comm, hu.coprime_iff_not_dvd]
          intro hd
          exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hd) (by omega)
      obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.mpr hcop
      apply hP2.ne_top
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 K) = (α : 𝓞 K) * ((2 * x : ℕ) : 𝓞 K) + (β : 𝓞 K) * (u : 𝓞 K) := by
        have := congrArg (Int.cast : ℤ → 𝓞 K) hαβ
        push_cast at this ⊢
        rw [this]
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h2x) (Ideal.mul_mem_left _ _ hu')
    refine ⟨{Ideal.span {ψ ⟨x, y⟩}, Ideal.span {ψ ⟨x, -y⟩}}, ?_, ?_⟩
    · have hs : gSigma u = u := by simp [gSigma, h1]
      intro P hP
      rw [Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl
      · exact ⟨hP1, hP10, by rw [hN1, hs]⟩
      · exact ⟨hP2, hP20, by rw [hN2, hs]⟩
    · rw [Finset.prod_pair hne, hN1, hN2]
      simp [gWeight, hu2, sq]
  · have hspan : Ideal.span {(u : 𝓞 K)} ≠ ⊤ := by
      intro h
      have := absNorm_span_natCast ψ u
      rw [h, Ideal.absNorm_top] at this
      nlinarith
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hspan
    have huQ : (u : 𝓞 K) ∈ Q := hle (Ideal.mem_span_singleton_self _)
    have hQ0 : Q ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at huQ
      omega
    have hne1 : Ideal.absNorm Q ≠ 1 := fun h => hQ.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    obtain ⟨k, hk, hkN⟩ := (Nat.dvd_prime_pow hu).1 (absNorm_dvd_sq_of_mem ψ huQ)
    have hQN : Ideal.absNorm Q = u ^ 2 := by
      interval_cases k
      · exact absurd (by simpa using hkN) hne1
      · exact absurd (by simpa using hkN) (absNorm_ne_of_mod_four_eq_three ψ hu h3 hQ huQ)
      · exact hkN
    refine ⟨{Q}, ?_, ?_⟩
    · intro P hP
      rw [Finset.mem_singleton] at hP
      subst hP
      exact ⟨hQ.isPrime, hQ0, by simp [gSigma, h3, hQN]⟩
    · rw [Finset.prod_singleton, hQN]
      simp [gWeight, hu2]

/-- The product of the weights of primes whose Gaussian norms are at most `N(π_n)` is at most
the primorial norm `N(π_n#)`. -/
private lemma prod_gWeight_le {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K)
    (U : Finset ℕ) (hU : ∀ u ∈ U, u.Prime) (n : ℕ)
    (hle : ∀ u ∈ U, gSigma u ≤ quadPrimeNorm K n) :
    ∏ u ∈ U, gWeight u ≤ quadPrimorialNorm K n := by
  classical
  choose! I hI using fun u (hu : u ∈ U) => exists_ideals_of_prime ψ (hU u hu)
  set S : Set (Ideal (𝓞 K)) :=
    {P : Ideal (𝓞 K) | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ quadPrimeNorm K n} with hS
  have hSfin : S.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_le (quadPrimeNorm K n)).subset (fun _ h => h.2.2)
  have hdisj : (U : Set ℕ).PairwiseDisjoint I := by
    intro u hu v hv huv
    rw [Function.onFun, Finset.disjoint_left]
    intro P hPu hPv
    apply huv
    have h1 := (hI u hu).1 P hPu
    have h2 := (hI v hv).1 P hPv
    exact gSigma_injective (hU u hu) (hU v hv) (h1.2.2.symm.trans h2.2.2)
  have hsub : U.biUnion I ⊆ hSfin.toFinset := by
    intro P hP
    obtain ⟨u, hu, hPu⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨h1, h2, h3⟩ := (hI u hu).1 P hPu
    exact hSfin.mem_toFinset.mpr ⟨h1, h2, h3 ▸ hle u hu⟩
  rw [quadPrimorialNorm, finprod_mem_eq_finite_toFinset_prod _ hSfin]
  calc ∏ u ∈ U, gWeight u = ∏ u ∈ U, ∏ P ∈ I u, Ideal.absNorm P :=
        Finset.prod_congr rfl (fun u hu => ((hI u hu).2).symm)
    _ = ∏ P ∈ U.biUnion I, Ideal.absNorm P := (Finset.prod_biUnion hdisj).symm
    _ ≤ ∏ P ∈ hSfin.toFinset, Ideal.absNorm P := by
        apply Finset.prod_le_prod_of_subset_of_one_le hsub
        intro P hP _
        have hP0 := (hSfin.mem_toFinset.mp hP).2.1
        rw [Nat.one_le_iff_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff]
        exact hP0

/-- The norms of nonzero prime ideals of `ℤ[i]`, as a decidable predicate. -/
private def IsGNorm (x : ℕ) : Prop := ∃ p < x + 1, gSigma p = x ∧ p.Prime

private instance instDecidablePredIsGNorm : DecidablePred IsGNorm :=
  inferInstanceAs (DecidablePred fun x => ∃ p < x + 1, gSigma p = x ∧ p.Prime)

/-- The nonzero Gaussian prime ideal norms are the split or ramified primes and the squares
of the inert primes. -/
lemma gaussian_primeNorm_predicate {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K) :
    (fun x => ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = x) =
      (fun x => ∃ p < x + 1, (if p % 4 = 3 then p ^ 2 else p) = x ∧ p.Prime) := by
  change _ = IsGNorm
  funext x
  apply propext
  constructor
  · rintro ⟨P, hP, hP0, rfl⟩
    obtain ⟨p, hp, hN⟩ := absNorm_eq_gSigma ψ hP hP0
    exact ⟨p, by rw [hN]; exact Nat.lt_succ_of_le (le_gSigma p), hN.symm, hp⟩
  · rintro ⟨p, -, rfl, hp⟩
    obtain ⟨I, hI, hprod⟩ := exists_ideals_of_prime ψ hp
    obtain ⟨P, hP⟩ : I.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      rw [Finset.prod_empty] at hprod
      have := hp.two_le
      unfold gWeight at hprod
      split_ifs at hprod <;> nlinarith
    exact ⟨P, (hI P hP).1, (hI P hP).2.1, (hI P hP).2.2⟩

private lemma quadPrimeNorm_succ_eq {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K)
    (k : ℕ) : quadPrimeNorm K (k + 1) = Nat.nth IsGNorm k := by
  rw [quadPrimeNorm_succ_eq_nth, gaussian_primeNorm_predicate ψ]
  rfl

private lemma isGNorm_infinite {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K) :
    (Set.ofPred IsGNorm).Infinite := by
  have h := infinite_setOfPred_exists_isPrime_ne_bot_absNorm_eq (K := K)
  rwa [gaussian_primeNorm_predicate ψ] at h

private lemma two_le_of_isGNorm {x : ℕ} (hx : IsGNorm x) : 2 ≤ x := by
  obtain ⟨p, -, rfl, hp⟩ := hx
  exact hp.two_le.trans (le_gSigma p)

/-- The primes whose Gaussian norm is at most `X`. -/
private def gU (X : ℕ) : Finset ℕ := (Finset.range (X + 1)).filter (fun p => p.Prime ∧ gSigma p ≤ X)

private lemma card_gU (X : ℕ) : (gU X).card = Nat.count IsGNorm (X + 1) := by
  rw [Nat.count_eq_card_filter_range]
  have himg : (Finset.range (X + 1)).filter IsGNorm = (gU X).image gSigma := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, gU]
    constructor
    · rintro ⟨hx, p, -, hpx, hpp⟩
      have := le_gSigma p
      exact ⟨p, ⟨by omega, hpp, by omega⟩, hpx⟩
    · rintro ⟨p, ⟨-, hpp, hle⟩, rfl⟩
      exact ⟨by omega, p, Nat.lt_succ_of_le (le_gSigma p), rfl, hpp⟩
  rw [himg, Finset.card_image_of_injOn]
  intro p hp q hq h
  exact gSigma_injective (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hq).2.1 h

private lemma count_nth_succ (hinf : (Set.ofPred IsGNorm).Infinite) (m : ℕ) :
    Nat.count IsGNorm (Nat.nth IsGNorm m + 1) = m + 1 := by
  simp [Nat.count_succ, Nat.count_nth_of_infinite hinf, Nat.nth_mem_of_infinite hinf m]

private lemma nth_succ_le (hinf : (Set.ofPred IsGNorm).Infinite) {m y : ℕ} (hy : IsGNorm y)
    (hlt : Nat.nth IsGNorm m < y) : Nat.nth IsGNorm (m + 1) ≤ y := by
  have hc : m + 1 ≤ Nat.count IsGNorm y := by
    rw [← count_nth_succ hinf m]
    exact Nat.count_monotone _ hlt
  calc Nat.nth IsGNorm (m + 1) ≤ Nat.nth IsGNorm (Nat.count IsGNorm y) :=
        Nat.nth_monotone hinf hc
    _ = y := Nat.nth_count hy

private lemma nth_eq_of_count {k v : ℕ} (hv : IsGNorm v) (hc : Nat.count IsGNorm v = k) :
    Nat.nth IsGNorm k = v :=
  hc ▸ Nat.nth_count hv

private lemma sq_prod_le (U : Finset ℕ) :
    (∏ u ∈ U, u) ^ 2 ≤ 2 * ∏ u ∈ U, gWeight u := by
  classical
  rw [← Finset.prod_pow]
  by_cases h2 : 2 ∈ U
  · rw [← Finset.mul_prod_erase U _ h2, ← Finset.mul_prod_erase U gWeight h2]
    have : ∏ u ∈ U.erase 2, u ^ 2 = ∏ u ∈ U.erase 2, gWeight u := by
      refine Finset.prod_congr rfl (fun u hu => ?_)
      simp [gWeight, Finset.ne_of_mem_erase hu]
    rw [this]
    have hg2 : gWeight 2 = 2 := rfl
    exact le_of_eq (by rw [hg2]; ring)
  · have : ∏ u ∈ U, u ^ 2 = ∏ u ∈ U, gWeight u := by
      refine Finset.prod_congr rfl (fun u hu => ?_)
      have : u ≠ 2 := fun h => h2 (h ▸ hu)
      simp [gWeight, this]
    rw [this]
    omega

private lemma seed_of {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K) {n e : ℕ}
    (U : Finset ℕ) (hU : ∀ u ∈ U, u.Prime) (hle : ∀ u ∈ U, gSigma u ≤ quadPrimeNorm K n)
    (hlt : quadPrimeNorm K (n + 1) ^ e < ∏ u ∈ U, gWeight u) :
    quadPrimeNorm K (n + 1) ^ e < quadPrimorialNorm K n :=
  hlt.trans_le (prod_gWeight_le ψ U hU n hle)

private lemma small_case : ∀ q < 43, q.Prime →
    2 * q ^ 16 < (primorial (q - 1) * (q + 1) ^ (13 - (Nat.primesLE (q - 1)).card)) ^ 2 := by
  decide

private lemma primorial_97 : primorial 97 = 2305567963945518424753102147331756070 := by
  decide

private lemma primorial_42 : primorial 42 = 304250263527210 := by
  decide

private lemma primorial_59 : primorial 59 = 1922760350154212639070 := by
  decide

/-- For `m ≥ 42`, twice the sixteenth power of `m + 1` is below the square of `m#`. -/
private lemma primorial_sq_gt (m : ℕ) (hm : 42 ≤ m) : 2 * (m + 1) ^ 16 < primorial m ^ 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hsmall : m ≤ 1100
    · by_cases h58 : m ≤ 58
      · have h1 : 304250263527210 ≤ primorial m := primorial_42 ▸ primorial_mono hm
        calc 2 * (m + 1) ^ 16 ≤ 2 * 59 ^ 16 :=
              Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 16)
          _ < 304250263527210 ^ 2 := by norm_num
          _ ≤ primorial m ^ 2 := Nat.pow_le_pow_left h1 2
      · by_cases h96 : m ≤ 96
        · have h1 : 1922760350154212639070 ≤ primorial m :=
            primorial_59 ▸ primorial_mono (by omega)
          calc 2 * (m + 1) ^ 16 ≤ 2 * 97 ^ 16 :=
                Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 16)
            _ < 1922760350154212639070 ^ 2 := by norm_num
            _ ≤ primorial m ^ 2 := Nat.pow_le_pow_left h1 2
        · have h1 : 2305567963945518424753102147331756070 ≤ primorial m :=
            primorial_97 ▸ primorial_mono (by omega)
          calc 2 * (m + 1) ^ 16 ≤ 2 * 1101 ^ 16 :=
                Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 16)
            _ < 2305567963945518424753102147331756070 ^ 2 := by norm_num
            _ ≤ primorial m ^ 2 := Nat.pow_le_pow_left h1 2
    · set h := m / 2 with hh
      have hh42 : 42 ≤ h := by omega
      obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul h (by omega)
      have hih := ih h (by omega) hh42
      have hle : primorial h * p ≤ primorial m := by
        have hsub : (Nat.primesLE h) ∪ {p} ⊆ Nat.primesLE m := by
          intro x hx
          rcases Finset.mem_union.1 hx with hx | hx
          · have := Nat.mem_primesLE.1 hx
            exact Nat.mem_primesLE.2 ⟨by omega, this.2⟩
          · rw [Finset.mem_singleton] at hx
            subst hx
            exact Nat.mem_primesLE.2 ⟨by omega, hp⟩
        have hdisj : Disjoint (Nat.primesLE h) {p} := by
          rw [Finset.disjoint_singleton_right]
          intro hmem
          have := (Nat.mem_primesLE.1 hmem).1
          omega
        calc primorial h * p = ∏ x ∈ (Nat.primesLE h) ∪ {p}, x := by
              rw [Finset.prod_union hdisj, Finset.prod_singleton]
              rfl
          _ ≤ ∏ x ∈ Nat.primesLE m, x :=
              Finset.prod_le_prod_of_subset_of_one_le hsub
                (fun x hx _ => (Nat.mem_primesLE.1 hx |>.2).one_lt.le)
      have hmh : m + 1 ≤ 2 * (h + 1) := by omega
      have hpow : (m + 1) ^ 16 ≤ 2 ^ 16 * (h + 1) ^ 16 := by
        calc (m + 1) ^ 16 ≤ (2 * (h + 1)) ^ 16 := Nat.pow_le_pow_left hmh 16
          _ = 2 ^ 16 * (h + 1) ^ 16 := by ring
      have hp256 : 2 ^ 16 ≤ p ^ 2 := by
        calc 2 ^ 16 = 256 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc 2 * (m + 1) ^ 16 ≤ 2 ^ 16 * (2 * (h + 1) ^ 16) := by linarith
        _ < 2 ^ 16 * primorial h ^ 2 := Nat.mul_lt_mul_of_pos_left hih (by norm_num)
        _ ≤ p ^ 2 * primorial h ^ 2 := Nat.mul_le_mul_right _ hp256
        _ = (primorial h * p) ^ 2 := by ring
        _ ≤ primorial m ^ 2 := Nat.pow_le_pow_left hle 2

/-- Any thirteen or more distinct primes leave out a prime `q` with `2 q^16` below the square of
their product. -/
private lemma exists_prime_not_mem (U : Finset ℕ) (hU : ∀ u ∈ U, u.Prime) (hcard : 13 ≤ U.card) :
    ∃ q, q.Prime ∧ q ∉ U ∧ 2 * q ^ 16 < (∏ u ∈ U, u) ^ 2 := by
  classical
  have hex : ∃ q, q.Prime ∧ q ∉ U := by
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (U.sup id + 1)
    refine ⟨q, hq2, fun hq => ?_⟩
    have := Finset.le_sup (f := id) hq
    rw [id] at this
    omega
  have hq : (Nat.find hex).Prime ∧ Nat.find hex ∉ U := Nat.find_spec hex
  have hmin : ∀ p < Nat.find hex, p.Prime → p ∈ U := fun p hp hpp => by
    by_contra h
    exact Nat.find_min hex hp ⟨hpp, h⟩
  set q := Nat.find hex with hqdef
  refine ⟨q, hq.1, hq.2, ?_⟩
  have hq2 := hq.1.two_le
  have hV : U.filter (· < q) = Nat.primesLE (q - 1) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨hpU, hpq⟩
      exact ⟨by omega, hU p hpU⟩
    · rintro ⟨hpq, hpp⟩
      exact ⟨hmin p (by omega) hpp, by omega⟩
  have hW : ∀ u ∈ U.filter (fun u => ¬ u < q), q + 1 ≤ u := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have : u ≠ q := fun h => hq.2 (h ▸ hu.1)
    omega
  have hcardVW := Finset.card_filter_add_card_filter_not (s := U) (fun u => u < q)
  have hprod : ∏ u ∈ U, u = (∏ u ∈ U.filter (· < q), u) *
      ∏ u ∈ U.filter (fun u => ¬ u < q), u :=
    (Finset.prod_filter_mul_prod_filter_not U (fun u => u < q) (fun u => u)).symm
  have hVprod : ∏ u ∈ U.filter (· < q), u = primorial (q - 1) := by
    rw [hV]
    rfl
  have hWprod := Finset.pow_card_le_prod (U.filter (fun u => ¬ u < q)) (fun u => u) (q + 1) hW
  by_cases hq43 : 43 ≤ q
  · have h1 := primorial_sq_gt (q - 1) (by omega)
    rw [show q - 1 + 1 = q by omega] at h1
    have hWpos : 1 ≤ ∏ u ∈ U.filter (fun u => ¬ u < q), u :=
      (Nat.one_le_pow _ _ (by omega)).trans hWprod
    calc 2 * q ^ 16 < primorial (q - 1) ^ 2 := h1
      _ ≤ (∏ u ∈ U, u) ^ 2 := by
        apply Nat.pow_le_pow_left
        rw [hprod, hVprod]
        exact Nat.le_mul_of_pos_right _ hWpos
  · have h1 := small_case q (by omega) hq.1
    have hle : primorial (q - 1) * (q + 1) ^ (13 - (Nat.primesLE (q - 1)).card) ≤
        ∏ u ∈ U, u := by
      rw [hprod, hVprod]
      apply Nat.mul_le_mul_left
      refine le_trans (Nat.pow_le_pow_right (by omega) ?_) hWprod
      rw [← hV]
      omega
    exact h1.trans_le (Nat.pow_le_pow_left hle 2)

/-- The tail: for `n ≥ 13`, `N(π_{n+1})^8 < N(π_n#)`. -/
private lemma tail_bound {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K) (m : ℕ)
    (hm : 12 ≤ m) : quadPrimeNorm K (m + 2) ^ 8 < quadPrimorialNorm K (m + 1) := by
  have hinf := isGNorm_infinite ψ
  have hX : quadPrimeNorm K (m + 1) = Nat.nth IsGNorm m := quadPrimeNorm_succ_eq ψ m
  have hY : quadPrimeNorm K (m + 2) = Nat.nth IsGNorm (m + 1) := quadPrimeNorm_succ_eq ψ (m + 1)
  have hcard : (gU (Nat.nth IsGNorm m)).card = m + 1 := by rw [card_gU, count_nth_succ hinf]
  have hUprime : ∀ u ∈ gU (Nat.nth IsGNorm m), u.Prime := fun u hu => (Finset.mem_filter.mp hu).2.1
  obtain ⟨q, hq, hqU, hlt⟩ := exists_prime_not_mem _ hUprime (by omega)
  have hqX : Nat.nth IsGNorm m < gSigma q := by
    by_contra h
    apply hqU
    have := le_gSigma q
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, by omega⟩
  have hYle : Nat.nth IsGNorm (m + 1) ≤ gSigma q :=
    nth_succ_le hinf ⟨q, Nat.lt_succ_of_le (le_gSigma q), rfl, hq⟩ hqX
  have hprim := prod_gWeight_le ψ (gU (Nat.nth IsGNorm m)) hUprime (m + 1)
    (fun u hu => hX ▸ (Finset.mem_filter.mp hu).2.2)
  have hsq := sq_prod_le (gU (Nat.nth IsGNorm m))
  have hpow : Nat.nth IsGNorm (m + 1) ^ 8 ≤ q ^ 16 := by
    calc Nat.nth IsGNorm (m + 1) ^ 8 ≤ (q ^ 2) ^ 8 :=
          Nat.pow_le_pow_left (hYle.trans (gSigma_le_sq q)) 8
      _ = q ^ 16 := by ring
  rw [hY]
  linarith

private lemma seed {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K) (j e X Y : ℕ)
    (U : Finset ℕ) (hX : IsGNorm X ∧ Nat.count IsGNorm X = j)
    (hY : IsGNorm Y ∧ Nat.count IsGNorm Y = j + 1) (hU : ∀ u ∈ U, u.Prime ∧ gSigma u ≤ X)
    (hlt : Y ^ e < ∏ u ∈ U, gWeight u) :
    quadPrimeNorm K (j + 2) ^ e < quadPrimorialNorm K (j + 1) := by
  apply seed_of ψ U (fun u hu => (hU u hu).1)
  · rw [quadPrimeNorm_succ_eq ψ, nth_eq_of_count hX.1 hX.2]
    exact fun u hu => (hU u hu).2
  · rw [quadPrimeNorm_succ_eq ψ, nth_eq_of_count hY.1 hY.2]
    exact hlt

/-- The exponent available at index `n`. -/
private def gBound (n : ℕ) : ℕ :=
  if n = 3 then 2 else if n = 4 then 3 else if n = 5 then 5 else if n = 6 then 6 else 8

private lemma key_bound {K : Type*} [Field K] [NumberField K] (ψ : 𝔾 ≃ₐ[ℤ] 𝓞 K) (n : ℕ)
    (hn : 3 ≤ n) (e : ℕ) (he : e ≤ gBound n) :
    quadPrimeNorm K (n + 1) ^ e < quadPrimorialNorm K n := by
  have hone : 1 ≤ quadPrimeNorm K (n + 1) := by
    rw [quadPrimeNorm_succ_eq ψ]
    exact le_trans (by norm_num)
      (two_le_of_isGNorm (Nat.nth_mem_of_infinite (isGNorm_infinite ψ) n))
  have lower : ∀ {b : ℕ}, e ≤ b → quadPrimeNorm K (n + 1) ^ b < quadPrimorialNorm K n →
      quadPrimeNorm K (n + 1) ^ e < quadPrimorialNorm K n :=
    fun hb h => lt_of_le_of_lt (pow_le_pow_right₀ hone hb) h
  by_cases h12 : n ≤ 12
  · interval_cases n
    · refine lower he
        (seed ψ 2 2 9 13 {2, 3, 5} ?_ ?_ ?_ ?_) <;>
        decide +kernel
    · refine lower he
        (seed ψ 3 3 13 17 {2, 3, 5, 13} ?_ ?_ ?_ ?_) <;>
        decide +kernel
    · refine lower he
        (seed ψ 4 5 17 29 {2, 3, 5, 13, 17} ?_ ?_ ?_ ?_) <;>
        decide +kernel
    · refine lower he
        (seed ψ 5 6 29 37 {2, 3, 5, 13, 17, 29} ?_ ?_ ?_ ?_) <;>
        decide +kernel
    · refine lower he
        (seed ψ 6 8 37 41 {2, 3, 5, 13, 17, 29, 37} ?_ ?_ ?_ ?_) <;>
        decide +kernel
    · refine lower he
        (seed ψ 7 8 41 49 {2, 3, 5, 13, 17, 29, 37, 41} ?_ ?_ ?_ ?_) <;>
        decide +kernel
    · refine lower he
        (seed ψ 8 8 49 53 {2, 3, 5, 7, 13, 17, 29, 37, 41} ?_ ?_ ?_ ?_) <;>
        decide +kernel
    · refine lower he
        (seed ψ 9 8 53 61 {2, 3, 5, 7, 13, 17, 29, 37, 41, 53} ?_ ?_ ?_ ?_) <;>
        decide +kernel
    · refine lower he
        (seed ψ 10 8 61 73 {2, 3, 5, 7, 13, 17, 29, 37, 41, 53, 61} ?_ ?_ ?_ ?_) <;>
        decide +kernel
    · refine lower he
        (seed ψ 11 8 73 89 {2, 3, 5, 7, 13, 17, 29, 37, 41, 53, 61, 73} ?_ ?_ ?_ ?_) <;>
        decide +kernel
  · have he8 : e ≤ 8 := by
      unfold gBound at he
      split_ifs at he <;> omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact lower he8 (tail_bound ψ m (by omega))

end Helpers

/-- **Explicit primorial thresholds for the Gaussian integers.** Let $K$ be a number field of
discriminant $-4$ (so $K \cong \mathbb{Q}(i)$). Put $N(\pi_0) = 1$ and, for $n \ge 1$, let
$N(\pi_n)$ be the $n$-th smallest number that is the norm of a nonzero prime ideal of
$\mathcal{O}_K$; let $N(\pi_n\#)$ be the product of the norms of the nonzero prime ideals of
$\mathcal{O}_K$ of norm at most $N(\pi_n)$. For each pair $(\ell, n_\ell)$ among $(1, 3)$,
$(2, 4)$, $(3, 5)$, $(4, 5)$, $(5, 6)$, $(6, 7)$, $(7, 7)$ and every $n \ge n_\ell$,
$N(\pi_{n+1})^{\ell+1} < N(\pi_n\#)$.

Source: Hirofumi Nakai, Ken Sasaki and Konoka Yoshida, *Schatunowsky-type Theorems for Imaginary
Quadratic Integer Rings of Class Number One*, INTEGERS 26 (2026), Article A110, Proposition 5
(`integers-2026-A110-prop-5`). -/
public theorem gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm {K : Type*} [Field K]
    [NumberField K]
    (hK : discr K = -4) :
    ∀ p ∈ [(1, 3), (2, 4), (3, 5), (4, 5), (5, 6), (6, 7), (7, 7)], ∀ n ≥ p.2,
      quadPrimeNorm K (n + 1) ^ (p.1 + 1) < quadPrimorialNorm K n
    := by
  obtain ⟨ψ⟩ := nonempty_gaussianAlgEquiv_of_discr hK
  intro p hp n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hn ⊢ <;>
    exact key_bound ψ n (by omega) _ (by unfold gBound; split_ifs <;> omega)

end

end MetaMathlibExt
