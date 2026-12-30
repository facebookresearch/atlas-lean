/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic

/-!
# A sharp family for the prime exponent of the field discriminant

Eisenstein irreducibility determines the degree. The power-basis discriminant has no
prime factor except the defining prime. Removing its powers from the denominator of an
integral element proves maximality of the order, so this is the field discriminant.
-/

namespace MathlibExt.NumberTheory
open Algebra NumberField Polynomial
open scoped NumberField nonZeroDivisors

private theorem primeRadicalEisenstein {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    (X ^ n - C (p : ℤ)).IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  apply (monic_X_pow_sub_C _ hn).isEisensteinAt_of_mem_of_notMem
    ((Ideal.span_singleton_prime prime.ne_zero).mpr prime).ne_top
  · intro i hi
    rw [natDegree_X_pow_sub_C] at hi
    by_cases hz : i = 0
    · subst i; simp [coeff_X_pow, Ne.symm hn]
    · simp [coeff_X_pow, hi.ne, hz, Finsupp.single_eq_of_ne]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [coeff_sub, coeff_X_pow, ite_eq_right (Ne.symm hn), coeff_C_zero, zero_sub, dvd_neg]
    intro h
    have H : (p:ℤ)*p ∣ (p:ℤ)*1 := by simpa [pow_two] using h
    have h1 := (mul_dvd_mul_iff_left prime.ne_zero).mp H
    exact prime.not_isUnit (isUnit_of_dvd_one h1)

set_option maxHeartbeats 1500000 in
-- Comparing the integral and rational power bases requires elaborating both scalar towers.
/-- **A pure prime-power field attains the sharp discriminant exponent bound.**
Let $p$ be a prime, $a$ a positive integer and $n=p^a$. Let $K$ be a number field with
$K=\mathbb Q(\alpha)$ for some $\alpha\in K$ with $\alpha^n=p$. Then $K$ has degree $n$ over
$\mathbb Q$ and its field discriminant has absolute value $p^{an+n-1}$. In particular its
exponent at $p$ is $an+n-1$.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 14,
Lemma 14.29 and Remark 14.30, p. 10,
<https://math.mit.edu/classes/18.785/2021fa/LectureNotes14.pdf>.
Remark 14.30 gives the family $X^{p^e}-p$ (here $e=a$) attaining the bound of Lemma 14.29; the
full formula for the absolute discriminant is derived here. -/
public theorem pure_prime_power_field_attains_discriminant_exponent_bound
    (K : Type*) [Field K] [NumberField K] {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (α : K) (hα : α ^ (p ^ a) = p) (hgen : Algebra.adjoin ℚ {α} = ⊤) :
    let n := p ^ a
    Module.finrank ℚ K = n ∧ (NumberField.discr K).natAbs = p ^ (a*n+(n-1)) ∧
      padicValNat p (NumberField.discr K).natAbs = a*n+(n-1) := by
  classical
  let n := p ^ a
  let k := a * n + (n - 1)
  have hn : n ≠ 0 := pow_ne_zero _ hp.ne_zero
  have htwo : 1 < n := one_lt_pow₀ hp.one_lt ha.ne'
  let f := X ^ n - C (p : ℤ)
  have mon : f.Monic := monic_X_pow_sub_C _ hn
  have natD : f.natDegree = n := natDegree_X_pow_sub_C _
  have eis : f.IsEisensteinAt (Ideal.span {(p : ℤ)}) := primeRadicalEisenstein hp hn
  have pri : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have irr : Irreducible f := eis.irreducible ((Ideal.span_singleton_prime pri.ne_zero).mpr pri)
    mon.isPrimitive (by rw [natD]; omega)
  have root : aeval α f = 0 := by simpa [f, sub_eq_zero] using hα
  have hInt : IsIntegral ℤ α := ⟨f, mon, root⟩
  have eqf : f.map (algebraMap ℤ ℚ) = X ^ n - C (p:ℚ) := by simp [f]
  have irq := (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp irr
  have rq : aeval α (f.map (algebraMap ℤ ℚ)) = 0 := by rwa [aeval_map_algebraMap]
  have minq : minpoly ℚ α = f.map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic irq rq (mon.map _)).symm
  have minZ : minpoly ℤ α = f := (map_injective _ (algebraMap ℤ ℚ).injective_int) <|
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hInt).symm.trans minq
  let B := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) α) hgen
  have bg : B.gen = α := PowerBasis.ofAdjoinEqTop_gen ..
  have minQ : minpoly ℚ B.gen = X ^ n - C (p : ℚ) := by
    rw [bg,minq,eqf]
  have dim : B.dim = n := by rw [← B.natDegree_minpoly, minQ, natDegree_X_pow_sub_C]
  have degree : Module.finrank ℚ K = n := B.finrank.trans dim
  have normG : Algebra.norm ℚ B.gen = -((-1)^n * (p:ℚ)) := by
    simpa [minQ,dim,coeff_X_pow,Ne.symm hn] using B.norm_gen_eq_coeff_zero_minpoly
  have hd : |Algebra.discr ℚ B.basis| = (p : ℚ)^k := by
    rw [Algebra.discr_powerBasis_eq_norm]; rw [minQ]
    rw [derivative_sub,derivative_C,sub_zero,derivative_X_pow]
    simp only [map_mul,
      map_pow, aeval_X, map_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have normN : Algebra.norm ℚ (n : K) = (n : ℚ)^n := by
      simpa [degree] using Algebra.norm_algebraMap (R := ℚ) (S := K) (n : ℚ)
    rw [normN,normG]; simp [abs_mul, abs_pow, abs_of_nonneg (show (0:ℚ) ≤ n by positivity),
      abs_of_nonneg (show (0:ℚ) ≤ p by positivity)]
    simp [k, n, pow_add, pow_mul]
  have order : Algebra.adjoin ℤ {α} = integralClosure ℤ K := by
    apply le_antisymm (adjoin_le_integralClosure hInt)
    intro x hx
    have hx' : IsIntegral ℤ x := hx
    have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := B) (bg ▸ hInt) hx'
    have h' : ((p : ℤ)^k) • x ∈ Algebra.adjoin ℤ {B.gen} := by
      have H : |Algebra.discr ℚ B.basis| • x ∈ Algebra.adjoin ℤ {B.gen} := by
        rcases abs_choice (Algebra.discr ℚ B.basis) with hh | hh
        · rwa [hh]
        · rw [hh,neg_smul]; exact Subalgebra.neg_mem _ h
      rw [hd] at H; simpa [Algebra.smul_def] using H
    rw [← bg]; exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
      (B := B) pri (bg ▸ hInt) hx' h' (by simpa only [bg,minZ] using eis)
  let e : Algebra.adjoin ℤ {α} ≃ₐ[ℤ] 𝓞 K := Subalgebra.equivOfEq _ _ order
  let Cb := (Algebra.adjoin.powerBasis' hInt).map e
  have genC : (Cb.gen : K) = α := by
    change ((e (Algebra.adjoin.powerBasis' hInt).gen : 𝓞 K) : K) = α
    rw [Algebra.adjoin.powerBasis'_gen]; rfl
  have dimC : Cb.dim = B.dim := by rw [← Cb.finrank, ← B.finrank, RingOfIntegers.rank]
  have dQ : (NumberField.discr K : ℚ) = Algebra.discr ℚ B.basis := by
    change algebraMap ℤ ℚ (NumberField.discr K) = _
    rw [← NumberField.discr_eq_discr K Cb.basis, ← Algebra.discr_localizationLocalization ℤ ℤ⁰ K,
      ← Algebra.discr_reindex _ _ (finCongr dimC)]
    congr 1; ext i
    simp only [Function.comp_apply, Module.Basis.localizationLocalization_apply,
      PowerBasis.coe_basis, map_pow, genC,bg]; rfl
  have dA : (NumberField.discr K).natAbs = p ^ k := by
    rw [← dQ] at hd
    have hZ : |NumberField.discr K| = (p:ℤ)^k := by exact_mod_cast hd
    simpa [Int.natAbs_abs] using congrArg Int.natAbs hZ
  have primeFact : Fact p.Prime := ⟨hp⟩
  refine ⟨degree,dA,?_⟩
  rw [dA, Nat.padicValNat_def, Nat.multiplicity_prime_pow]

end MathlibExt.NumberTheory
