/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry10bEuleriansymmetry
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import MathlibExt.NumberTheory.JacobiSum.CubicCharacter
public import Mathlib.RingTheory.Trace.Defs
public import MathlibExt.NumberTheory.ArcSlSubstSl
public import MathlibExt.NumberTheory.SlHurwitzNumbers
public import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinRealPeriodEqBetaGamma

import Mathlib.Data.ZMod.Factorial
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.Wilson

/-!
# Point counts of Eisenstein twists

The split and inert point-count formulas in `MetaMathlibExt.eisensteinTwist_card_points`
follow from cubic Jacobi sums and Frobenius identities for Gauss sums.
-/

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry10bEuleriansymmetry NumberField

section Helpers

open Finset Polynomial

private lemma cube_root_sum {R : Type*} [CommRing R] [IsDomain R] {a : R}
    (ha : a ^ 3 = 1) (ha1 : a ≠ 1) : 1 + a + a ^ 2 = 0 := by
  have h : (a - 1) * (1 + a + a ^ 2) = 0 := by linear_combination ha
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ha1)

private lemma cubicChar_value_cube {F R : Type*} [Field F] [CommRing R]
    (χ : MulChar F R) (hχ : χ ^ 3 = 1) {a : F} (ha : a ≠ 0) : χ a ^ 3 = 1 := by
  rw [← MulChar.pow_apply' χ (by decide : 3 ≠ 0), hχ, MulChar.one_apply ha.isUnit]

private lemma cubicChar_neg_one {F R : Type*} [Field F] [CommRing R]
    (χ : MulChar F R) (hχ : χ ^ 3 = 1) : χ (-1) = 1 := by
  have h2 : χ (-1) ^ 2 = 1 := by rw [← map_pow]; simp
  have h3 := cubicChar_value_cube χ hχ (neg_ne_zero.mpr one_ne_zero)
  rwa [pow_succ, h2, one_mul] at h3

private lemma cubicFiber {F R : Type*} [Field F] [CommRing R] [IsDomain R]
    {ξ : F} (hξ : IsPrimitiveRoot ξ 3) (χ : MulChar F R) (hχ : χ ^ 3 = 1)
    (hker : ∀ {b : F}, b ≠ 0 → (χ b = 1 ↔ ∃ x : F, x ^ 3 = b)) (b : F) :
    (Nat.card {x : F // x ^ 3 = b} : R) = 1 + χ b + χ b ^ 2 := by
  classical
  by_cases hb : b = 0
  · subst b
    have he : {x : F // x ^ 3 = 0} ≃ {x : F // x = 0} := Equiv.subtypeEquivRight (by simp)
    rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_subtype_eq]
    simp [χ.map_zero]
  have hcard : Nat.card {x : F // x ^ 3 = b} = if ∃ x : F, x ^ 3 = b then 3 else 0 := by
    have he : {x : F // x ^ 3 = b} ≃ ↥(nthRootsFinset 3 b) :=
      Equiv.subtypeEquivRight fun _ ↦ (mem_nthRootsFinset (by decide) _).symm
    rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_coe, nthRootsFinset_def,
      Multiset.toFinset_card_of_nodup (hξ.nthRoots_nodup hb), hξ.card_nthRoots]
  by_cases hb1 : χ b = 1
  · rw [hcard, ite_eq_left ((hker hb).mp hb1)]
    norm_num [hb1]
  rw [hcard, ite_eq_right (mt (hker hb).mpr hb1)]
  have hb3 := cubicChar_value_cube χ hχ hb
  simpa only [Nat.cast_zero] using (cube_root_sum hb3 hb1).symm

private lemma cubicPoints {F R : Type*} [Field F] [Fintype F] [CommRing R] [IsDomain R]
    {ξ : F} (hξ : IsPrimitiveRoot ξ 3) (χ : MulChar F R) (hχ : χ ^ 3 = 1)
    (hker : ∀ {b : F}, b ≠ 0 → (χ b = 1 ↔ ∃ x : F, x ^ 3 = b))
    {a : F} (ha : a ≠ 0) :
    (Nat.card {xy : F × F // xy.2 ^ 2 + a * xy.2 = xy.1 ^ 3} : R) =
      Fintype.card F + χ a ^ 2 * jacobiSum χ χ +
        χ a * jacobiSum (χ ^ 2) (χ ^ 2) := by
  classical
  let e : {xy : F × F // xy.2 ^ 2 + a * xy.2 = xy.1 ^ 3} ≃
      Σ y : F, {x : F // x ^ 3 = y ^ 2 + a * y} :=
    { toFun := fun xy ↦ ⟨xy.1.2, xy.1.1, xy.2.symm⟩
      invFun := fun yx ↦ ⟨(yx.2.1, yx.1), yx.2.2.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hs := cubicChar_value_cube χ hχ ha
  have hs' : (χ a ^ 2) ^ 2 = χ a := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_succ, hs, one_mul]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  simp_rw [← Nat.card_eq_fintype_card, cubicFiber hξ χ hχ hker]
  rw [← Fintype.sum_equiv (Equiv.mulLeft₀ (-a) (neg_ne_zero.mpr ha)) _ _ (fun _ ↦ rfl)]
  simp only [Equiv.mulLeft₀_apply]
  have hr (t : F) : (-a * t) ^ 2 + a * (-a * t) = (-1) * a ^ 2 * t * (1 - t) := by ring
  simp_rw [hr, map_mul, map_pow, cubicChar_neg_one χ hχ, one_mul, mul_pow, hs']
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    jacobiSum, MulChar.pow_apply' χ (by decide : 2 ≠ 0), Finset.mul_sum]
  simp only [Nat.card_eq_fintype_card]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro t _
    ring
  · apply Finset.sum_congr rfl
    intro t _
    ring

private lemma pow_cube_iff {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : Fintype.card F - 1 = 3 * k) {a : F} (ha : a ≠ 0) :
    a ^ k = 1 ↔ ∃ x : F, x ^ 3 = a := by
  classical
  have hcard : Nat.card Fˣ = 3 * k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hk]
  have hgcd : (Nat.card Fˣ).gcd 3 = 3 := Nat.gcd_eq_right (hcard ▸ dvd_mul_right 3 k)
  let f : Fˣ →* Fˣ := powMonoidHom 3
  let g : Fˣ →* Fˣ := powMonoidHom k
  have he : f.range = g.ker := by
    apply Subgroup.eq_of_le_of_card_ge
    · rintro _ ⟨x, rfl⟩
      change (x ^ 3) ^ k = 1
      rw [← pow_mul, ← hcard, Nat.card_eq_fintype_card, pow_card_eq_one]
    · rw [IsCyclic.card_powMonoidHom_range, IsCyclic.card_powMonoidHom_ker, hgcd, hcard,
        Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
      exact (Nat.gcd_eq_right (dvd_mul_left k 3)).le
  let u : Fˣ := Units.mk0 a ha
  have hu : a ^ k = 1 ↔ u ∈ g.ker := by
    change a ^ k = 1 ↔ u ^ k = 1
    exact ⟨fun h ↦ Units.ext h, fun h ↦ congrArg Units.val h⟩
  rw [hu, ← he]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Units.val hx⟩
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := fun he ↦ ha (by simpa [he] using hx.symm)
    exact ⟨Units.mk0 x hx0, Units.ext hx⟩

private lemma roots_reduce_injective {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    (f : R →+* F) {ζ : R} (hζ : IsPrimitiveRoot ζ 3) (hfζ : IsPrimitiveRoot (f ζ) 3)
    {x y : R} (hx : x ^ 3 = 1) (hy : y ^ 3 = 1) (h : f x = f y) : x = y := by
  obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  obtain ⟨j, hj, rfl⟩ := hζ.eq_pow_of_pow_eq_one hy
  rw [map_pow, map_pow] at h
  rw [hfζ.pow_inj hi hj h]

private lemma exists_cubicChar {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Fintype F]
    (f : R →+* F) {ζ : R} (hζ : IsPrimitiveRoot ζ 3) (hfζ : IsPrimitiveRoot (f ζ) 3)
    {k : ℕ} (hk : Fintype.card F - 1 = 3 * k) :
    ∃ χ : MulChar F R, χ ^ 3 = 1 ∧ χ ≠ 1 ∧ ∀ a, f (χ a) = a ^ k := by
  classical
  have hk0 : k ≠ 0 := by have := Fintype.one_lt_card (α := F); omega
  have hex (a : F) : ∃ b : R, f b = a ^ k ∧ (a ≠ 0 → b ^ 3 = 1) ∧ (a = 0 → b = 0) := by
    by_cases ha : a = 0
    · subst a
      exact ⟨0, by simp [hk0]⟩
    have ha3 : (a ^ k) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm, ← hk, FiniteField.pow_card_sub_one_eq_one a ha]
    obtain ⟨i, _, hi⟩ := hfζ.eq_pow_of_pow_eq_one ha3
    exact ⟨ζ ^ i, by rw [map_pow, hi], fun _ ↦ by rw [← pow_mul, mul_comm, pow_mul,
      hζ.pow_eq_one, one_pow], fun h ↦ (ha h).elim⟩
  choose lift hl hl3 hl0 using hex
  let χ : MulChar F R :=
    { toFun := lift
      map_one' := by
        apply roots_reduce_injective f hζ hfζ (hl3 1 one_ne_zero) (by simp)
        rw [hl, one_pow, map_one]
      map_mul' := fun a b ↦ by
        by_cases ha : a = 0
        · simp [ha, hl0 0 rfl]
        by_cases hb : b = 0
        · simp [hb, hl0 0 rfl]
        apply roots_reduce_injective f hζ hfζ (hl3 _ (mul_ne_zero ha hb))
        · rw [mul_pow, hl3 a ha, hl3 b hb, mul_one]
        rw [hl, map_mul, hl, hl, mul_pow]
      map_nonunit' := fun a h ↦ hl0 a (by by_contra hne; exact h (Ne.isUnit hne)) }
  refine ⟨χ, ?_, ?_, hl⟩
  · refine MulChar.ext fun a ↦ ?_
    rw [MulChar.pow_apply' χ (by decide : 3 ≠ 0), MulChar.one_apply_coe]
    exact hl3 _ a.ne_zero
  · intro h
    have hg : ∀ x : Fˣ, x ^ k = 1 := fun x ↦ Units.ext <| by
      change (x : F) ^ k = (1 : F)
      rw [← hl, show lift (x : F) = χ (x : F) by rfl, h, MulChar.one_apply_coe, map_one]
    have hd := (FiniteField.forall_pow_eq_one_iff (K := F) k).mp hg
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd
    omega

private lemma primitive_cube_of_pow {F : Type*} [CommMonoid F] {x : F} (hx : x ^ 3 = 1)
    (hx1 : x ≠ 1) : IsPrimitiveRoot x 3 := by
  rw [IsPrimitiveRoot.iff_orderOf]
  exact (Nat.dvd_prime Nat.prime_three |>.mp (orderOf_dvd_of_pow_eq_one hx)).resolve_left
    (fun h ↦ hx1 (orderOf_eq_one_iff.mp h))

private lemma split_absNorm {K : Type*} [Field K] [NumberField K] (μ : 𝓞 K) (p : ℕ)
    (hN : Algebra.norm ℤ μ = p) : (Ideal.span {μ}).absNorm = p := by
  rw [Ideal.absNorm_span_singleton, hN, Int.natAbs_natCast]

private lemma split_maximal {K : Type*} [Field K] [NumberField K] (μ : 𝓞 K) (p : ℕ)
    (hp : p.Prime) (hN : Algebra.norm ℤ μ = p) : (Ideal.span {μ}).IsMaximal := by
  have hprime : (Ideal.span {μ}).IsPrime := Ideal.isPrime_of_irreducible_absNorm
    (by rw [split_absNorm μ p hN]; exact (Nat.irreducible_iff_nat_prime p).mpr hp)
  apply hprime.isMaximal
  intro he
  have hz := split_absNorm μ p hN
  rw [he, Ideal.absNorm_bot] at hz
  exact hp.ne_zero hz.symm

section Eisenstein

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

private noncomputable def conjugation (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] : K ≃ₐ[ℚ] K :=
  (IsCyclotomicExtension.autEquivPow K
    (Polynomial.cyclotomic.irreducible_rat (n := 3) (by decide))).symm (-1)

private noncomputable def integralConjugation (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] : 𝓞 K ≃+* 𝓞 K :=
  RingOfIntegers.mapRingEquiv (conjugation K).toRingEquiv

private lemma conjugation_cube {x : K} (hx : x ^ 3 = 1) : conjugation K x = x ^ 2 := by
  rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one K
    (Polynomial.cyclotomic.irreducible_rat (by decide)) _ hx, conjugation,
    MulEquiv.apply_symm_apply]
  rfl

private lemma integralConjugation_cube {x : 𝓞 K} (hx : x ^ 3 = 1) :
    integralConjugation K x = x ^ 2 := by
  apply RingOfIntegers.coe_injective
  rw [map_pow]
  exact conjugation_cube (by simp only [← map_pow, hx, map_one])

private lemma conjugation_ne_one : conjugation K ≠ 1 := by
  intro h
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have he := conjugation_cube hζ.pow_eq_one
  rw [h, AlgEquiv.one_apply, pow_two] at he
  apply hζ.ne_one (by decide)
  apply mul_left_cancel₀ (hζ.ne_zero (by decide))
  simpa only [mul_one] using he.symm

open scoped Classical in
private lemma automorphisms_eq_pair :
    (Finset.univ : Finset (K ≃ₐ[ℚ] K)) = {1, conjugation K} := by
  classical
  have := IsCyclotomicExtension.isGalois {3} ℚ K
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      IsCyclotomicExtension.Rat.finrank 3 K]
    decide
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, hcard, Finset.card_pair (Ne.symm (conjugation_ne_one (K := K)))]

private lemma norm_eq_conj_mul (x : 𝓞 K) :
    (Algebra.norm ℤ x : 𝓞 K) = x * integralConjugation K x := by
  classical
  have := IsCyclotomicExtension.isGalois {3} ℚ K
  have h := Algebra.norm_eq_prod_automorphisms ℚ (x : K)
  rw [automorphisms_eq_pair, Finset.prod_pair (Ne.symm conjugation_ne_one), AlgEquiv.one_apply,
    ← Algebra.coe_norm_int] at h
  apply RingOfIntegers.coe_injective
  simpa [integralConjugation, RingOfIntegers.mapRingEquiv_apply] using h

private lemma trace_eq_conj_add (x : 𝓞 K) :
    (Algebra.trace ℤ (𝓞 K) x : 𝓞 K) = x + integralConjugation K x := by
  classical
  have := IsCyclotomicExtension.isGalois {3} ℚ K
  have h := trace_eq_sum_automorphisms (K := ℚ) (x : K)
  rw [automorphisms_eq_pair, Finset.sum_pair (Ne.symm conjugation_ne_one), AlgEquiv.one_apply,
    ← Algebra.coe_trace_int] at h
  apply RingOfIntegers.coe_injective
  simpa [integralConjugation, RingOfIntegers.mapRingEquiv_apply] using h

private lemma integralConjugation_primary {x : 𝓞 K} (hx : (3 : 𝓞 K) ∣ x - 1) :
    (3 : 𝓞 K) ∣ integralConjugation K x - 1 := by
  simpa only [map_ofNat, map_sub, map_one] using map_dvd (integralConjugation K) hx

private lemma split_mod_three (μ : 𝓞 K) (hμ : (3 : 𝓞 K) ∣ μ - 1) (p : ℕ)
    (hN : Algebra.norm ℤ μ = p) : p % 3 = 1 := by
  have hη := IsCyclotomicExtension.zeta_spec 3 ℚ K
  let σ := integralConjugation K
  have hσ : (3 : 𝓞 K) ∣ σ μ - 1 := integralConjugation_primary hμ
  have hn : (p : 𝓞 K) = μ * σ μ := by simpa [hN] using norm_eq_conj_mul μ
  have hdiv : (3 : 𝓞 K) ∣ (p : 𝓞 K) - 1 := by
    rw [hn, show μ * σ μ - 1 = (μ - 1) * σ μ + (σ μ - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hμ _) hσ
  have hη3 : hη.toInteger - 1 ∣ (3 : 𝓞 K) := by
    simpa using (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' 3 hη (n := 3)).mpr dvd_rfl
  have h := (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' 3 hη (n := (p : ℤ) - 1)).mp
    (by push_cast; exact hη3.trans hdiv)
  omega

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma reduce_primitive {F : Type*} [Field F] (f : 𝓞 K →+* F)
    (h3 : (3 : F) ≠ 0) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ 3) : IsPrimitiveRoot (f ζ) 3 := by
  apply primitive_cube_of_pow (by simp [← map_pow, hζ.pow_eq_one])
  intro he
  have h := congrArg f (cube_root_sum hζ.pow_eq_one (hζ.ne_one (by decide)))
  apply h3
  simp only [map_add, map_one, map_pow, he, one_pow, map_zero] at h
  linear_combination h

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma residue_eq_iff_dvd (μ a b : 𝓞 K) :
    Ideal.Quotient.mk (Ideal.span {μ}) a = Ideal.Quotient.mk (Ideal.span {μ}) b ↔ μ ∣ a - b := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma residue_natCast_eq_zero (μ : 𝓞 K) (p : ℕ)
    (hN : (Ideal.span {μ}).absNorm = p) :
    (p : 𝓞 K ⧸ Ideal.span {μ}) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, ← hN]
  exact Ideal.absNorm_mem _

private lemma split_character (μ : 𝓞 K) (hμ : (3 : 𝓞 K) ∣ μ - 1) (p : ℕ)
    (hp : p.Prime) (hN : Algebra.norm ℤ μ = p) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ 3)
    [hmax : (Ideal.span {μ}).IsMaximal] [Fintype (𝓞 K ⧸ Ideal.span {μ})] :
    letI : Field (𝓞 K ⧸ Ideal.span {μ}) := Ideal.Quotient.field _
    ∃ χ : MulChar (𝓞 K ⧸ Ideal.span {μ}) (𝓞 K),
      χ ^ 3 = 1 ∧ χ ≠ 1 ∧
        (∀ a, Ideal.Quotient.mk (Ideal.span {μ}) (χ a) = a ^ ((p - 1) / 3)) ∧
        jacobiSum χ χ = -μ := by
  classical
  let F := 𝓞 K ⧸ Ideal.span {μ}
  let : Field F := Ideal.Quotient.field _
  let f : 𝓞 K →+* F := Ideal.Quotient.mk _
  have hc : Fintype.card F = p := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, split_absNorm μ p hN]
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr
    (residue_natCast_eq_zero μ p (split_absNorm μ p hN))
  have hp3 := split_mod_three μ hμ p hN
  have h3 : (3 : F) ≠ 0 := by
    have h := CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_three (p := p) (by omega)
    exact h
  have hζ' := reduce_primitive f h3 hζ
  obtain ⟨χ, hχ3, hχ1, hχ⟩ := exists_cubicChar f hζ hζ'
    (k := (p - 1) / 3) (by rw [hc]; omega)
  refine ⟨χ, hχ3, hχ1, hχ, ?_⟩
  let e : ZMod p ≃+* F := ZMod.ringEquiv F hc
  let χ' : MulChar (ZMod p) (𝓞 K) :=
    { toFun := fun a ↦ χ (e a)
      map_one' := by simp
      map_mul' := fun a b ↦ by rw [map_mul, map_mul]
      map_nonunit' := fun a ha ↦ χ.map_nonunit (fun h ↦ ha (by simpa using h.map e.symm)) }
  have hχ' (t : ℤ) : μ ∣ (t : 𝓞 K) ^ ((p - 1) / 3) - χ' t := by
    apply (residue_eq_iff_dvd _ _ _).mp
    change f _ = f (χ (e (t : ZMod p)))
    rw [hχ, map_pow, map_intCast, map_intCast]
  rw [← (jacobiSum_quadraticChar_cubicResidueChar K μ hμ p hN χ' hχ').2]
  symm
  unfold jacobiSum
  exact Fintype.sum_equiv e.toEquiv _ _ (fun a ↦ by
    change χ (e a) * χ (e (1 - a)) = χ (e a) * χ (1 - e a)
    rw [map_sub, map_one])

private lemma inert_absNorm (q : ℕ) :
    (Ideal.span {(q : 𝓞 K)}).absNorm = q ^ 2 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank,
    IsCyclotomicExtension.Rat.finrank 3 K, show Nat.totient 3 = 2 by decide]

private lemma inert_maximal (q : ℕ) (hq : q.Prime) (hq3 : q % 3 = 2) :
    (Ideal.span {(q : 𝓞 K)}).IsMaximal := by
  let I : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hI : I.IsMaximal := by
    have hp := Nat.prime_iff_prime_int.mp hq
    apply ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    simpa using hp.ne_zero
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P, hP, hPI⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) I
  have : P.IsPrime := hP.isPrime
  have : P.LiesOver I := hPI
  have hf : P.inertiaDeg ℤ = 2 := by
    have hn : ¬ q ∣ 3 := by
      intro hd
      have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd
      omega
    rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd q K P (m := 3) hn]
    have he : (q : ZMod 3) = -1 := by
      rw [← ZMod.natCast_mod q 3, hq3]
      decide
    rw [he, orderOf_neg_one, ZMod.ringChar_zmod_n]
    rfl
  have hNP : P.absNorm = q ^ 2 := by rw [← Ideal.pow_inertiaDeg q P, hf]
  have hle : Ideal.span {(q : 𝓞 K)} ≤ P := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have hmem : (q : ℤ) ∈ P.under ℤ := by
      rw [← Ideal.over_def P I]
      exact Ideal.subset_span (Set.mem_singleton _)
    simpa using hmem
  have he : Ideal.span {(q : 𝓞 K)} = P := by
    have hcard : ∀ J : Ideal (𝓞 K), Nat.card (𝓞 K ⧸ J) = J.absNorm :=
      fun J ↦ (Ideal.absNorm_eq_natCard J).symm
    have : Finite (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)}) :=
      Nat.finite_of_card_ne_zero (by rw [hcard, inert_absNorm]; exact pow_ne_zero _ hq.ne_zero)
    have : Finite (𝓞 K ⧸ P) :=
      Nat.finite_of_card_ne_zero (by rw [hcard, hNP]; exact pow_ne_zero _ hq.ne_zero)
    let := Fintype.ofFinite (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)})
    let := Fintype.ofFinite (𝓞 K ⧸ P)
    have hinj : Function.Injective (Ideal.Quotient.factor hle) := by
      refine ((Fintype.bijective_iff_surjective_and_card _).mpr
        ⟨Ideal.Quotient.factor_surjective hle, ?_⟩).1
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, hcard, hNP, inert_absNorm]
    apply le_antisymm hle
    intro x hx
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply hinj
    rw [Ideal.Quotient.factor_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  exact he ▸ hP

private lemma cubicChar_conj {F : Type*} [Field F] (χ : MulChar F (𝓞 K)) (hχ : χ ^ 3 = 1) :
    χ.ringHomComp (integralConjugation K).toRingHom = χ ^ 2 := by
  refine MulChar.ext fun a ↦ ?_
  rw [MulChar.ringHomComp_apply, MulChar.pow_apply' χ (by decide : 2 ≠ 0)]
  exact integralConjugation_cube (cubicChar_value_cube χ hχ a.ne_zero)

private lemma residue_point_formula {F : Type*} [Field F] [Fintype F]
    {ξ : F} (hξ : IsPrimitiveRoot ξ 3) (χ : MulChar F (𝓞 K)) (hχ : χ ^ 3 = 1)
    (hker : ∀ {b : F}, b ≠ 0 → (χ b = 1 ↔ ∃ x : F, x ^ 3 = b)) {a : F} (ha : a ≠ 0) :
    (Nat.card {xy : F × F // xy.2 ^ 2 + a * xy.2 = xy.1 ^ 3} : ℤ) =
      (Fintype.card F : ℤ) + Algebra.trace ℤ (𝓞 K) (χ a ^ 2 * jacobiSum χ χ) := by
  apply Int.cast_injective (α := 𝓞 K)
  push_cast
  have hJ := (jacobiSum_ringHomComp χ χ (integralConjugation K).toRingHom).symm
  rw [cubicChar_conj χ hχ] at hJ
  have ha3 := cubicChar_value_cube χ hχ ha
  have ha4 : (χ a ^ 2) ^ 2 = χ a := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_succ, ha3, one_mul]
  change integralConjugation K (jacobiSum χ χ) = jacobiSum (χ ^ 2) (χ ^ 2) at hJ
  rw [trace_eq_conj_add, cubicPoints hξ χ hχ hker ha, add_assoc, map_mul, map_pow,
    hJ, integralConjugation_cube ha3, ha4]

private lemma char_pow_mod_three {F R : Type*} [Field F] [CommRing R]
    (χ : MulChar F R) (hχ : χ ^ 3 = 1) (q : ℕ) : χ ^ q = χ ^ (q % 3) := by
  conv_lhs => rw [← Nat.mod_add_div q 3, pow_add, pow_mul, hχ, one_pow, mul_one]

private lemma char_square_eq_inv {F R : Type*} [Field F] [CommRing R]
    (χ : MulChar F R) (hχ : χ ^ 3 = 1) : χ ^ 2 = χ⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hχ])

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma cubicGauss {F G : Type*} [Field F] [Fintype F] [Field G]
    {q : ℕ} [Fact q.Prime] [CharP G q] (hq : (q : F) ≠ 0)
    (f : 𝓞 K →+* G) (χ : MulChar F (𝓞 K)) (hχ3 : χ ^ 3 = 1) (hχ1 : χ ≠ 1)
    (hfζ : ∀ a : F, a ≠ 0 → (f (χ a) = 1 → χ a = 1))
    (hc : ringChar F ≠ q) (hn : (Fintype.card F : G) ≠ 0) :
    (q % 3 = 1 →
      f (jacobiSum χ χ * Fintype.card F) ^ ((q - 1) / 3) = f (χ (q : F)) ^ 2) ∧
    (q % 3 = 2 →
      f (jacobiSum χ χ * Fintype.card F) ^ ((q + 1) / 3) =
        f (χ (q : F)) * Fintype.card F) := by
  have hcharG : ringChar G = q := ringChar.eq G q
  let ψ := AddChar.FiniteField.primitiveChar F G (by rwa [hcharG, ne_comm])
  let L := CyclotomicField ψ.n G
  let j : G →+* L := algebraMap G L
  have : CharP L q := (CharP.charP_iff_prime_eq_zero (Fact.out : q.Prime)).mpr (by
    rw [← map_natCast j, CharP.cast_eq_zero G q, map_zero])
  let η := χ.ringHomComp (j.comp f)
  have hη3 : η ^ 3 = 1 := by
    dsimp only [η]
    rw [MulChar.ringHomComp_pow, hχ3, MulChar.ringHomComp_one]
  have hη1 : η ≠ 1 := by
    intro h
    apply hχ1
    refine MulChar.ext fun a ↦ ?_
    rw [MulChar.one_apply_coe]
    apply hfζ _ a.ne_zero
    apply j.injective
    change η a = j 1
    rw [h, MulChar.one_apply_coe, map_one]
  have ho : orderOf η = 3 := by
    exact (Nat.dvd_prime Nat.prime_three |>.mp (orderOf_dvd_of_pow_eq_one hη3)).resolve_left
      (fun hh ↦ hη1 (orderOf_eq_one_iff.mp hh))
  let g := gaussSum η ψ.char
  have hg3 : g ^ 3 = j (f (jacobiSum χ χ * Fintype.card F)) := by
    have h := gaussSum_pow_eq_prod_jacobiSum
      (χ := η) (by rw [ho]; decide) ψ.prim
    rw [ho, show Finset.Ico 1 (3 - 1) = {1} by decide, Finset.prod_singleton, pow_one,
      cubicChar_neg_one η hη3, one_mul, jacobiSum_ringHomComp] at h
    simpa only [map_mul, map_natCast, RingHom.comp_apply, mul_comm] using h
  have hgn : g ≠ 0 := by
    apply gaussSum_ne_zero_of_nontrivial (χ := η) _ hη1 ψ.prim
    rwa [← map_natCast j, map_ne_zero_iff j j.injective]
  let u : Fˣ := Units.mk0 (q : F) hq
  have hu : (u : F) = q := rfl
  have hηu := cubicChar_value_cube η hη3 hq
  constructor
  · -- Frobenius fixes the cubic character values when the characteristic is one modulo three.
    intro hq3
    apply j.injective
    rw [map_pow, ← hg3, ← pow_mul, show 3 * ((q - 1) / 3) = q - 1 by omega]
    have hfrob : η (q : F) * g ^ q = g := by
      rw [gaussSum_frob q, char_pow_mod_three η hη3 q, hq3, pow_one, AddChar.pow_mulShift, ← hu]
      exact gaussSum_mulShift η ψ.char u
    rw [map_pow j]
    change g ^ (q - 1) = η (q : F) ^ 2
    apply mul_right_cancel₀ hgn
    rw [← pow_succ, Nat.sub_one_add_one_eq_of_pos (Fact.out : q.Prime).pos]
    have h : η (q : F) ^ 2 * (η (q : F) * g ^ q) = η (q : F) ^ 2 * g :=
      congrArg (η (q : F) ^ 2 * ·) hfrob
    rwa [← mul_assoc, ← pow_succ, hηu, one_mul] at h
  · -- Frobenius inverts the character values when the characteristic is two modulo three.
    intro hq3
    apply j.injective
    rw [map_pow, ← hg3, ← pow_mul, show 3 * ((q + 1) / 3) = q + 1 by omega, pow_succ]
    have hfrob : η (q : F) ^ 2 * g ^ q = gaussSum (η ^ 2) ψ.char := by
      rw [gaussSum_frob q, char_pow_mod_three η hη3 q, hq3, AddChar.pow_mulShift, ← hu,
        ← MulChar.pow_apply' η (by decide : 2 ≠ 0)]
      exact gaussSum_mulShift (η ^ 2) ψ.char u
    have hprod : gaussSum (η ^ 2) ψ.char * g = (Fintype.card F : L) := by
      rw [mul_comm]
      have hh := gaussSum_mul_gaussSum_pow_orderOf_sub_one hη1 ψ.prim
      rwa [ho, cubicChar_neg_one η hη3, one_mul] at hh
    rw [map_mul j, map_natCast j]
    change g ^ q * g = η (q : F) * Fintype.card F
    rw [← hprod, ← hfrob]
    rw [← mul_assoc, ← mul_assoc, ← pow_succ', hηu, one_mul]

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma root_of_mem {ζ ω : 𝓞 K} (hζ : IsPrimitiveRoot ζ 3)
    (hω : ω ∈ ({1, ζ, ζ ^ 2} : Set (𝓞 K))) : ω ^ 3 = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
  rcases hω with rfl | rfl | rfl
  · exact one_pow 3
  · exact hζ.pow_eq_one
  · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

private lemma char_kernel {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Fintype F]
    {ζ : R} (hζ : IsPrimitiveRoot ζ 3) {f : R →+* F} (hfζ : IsPrimitiveRoot (f ζ) 3)
    {k : ℕ} (hk : Fintype.card F - 1 = 3 * k) (χ : MulChar F R) (hχ3 : χ ^ 3 = 1)
    (hχ : ∀ a, f (χ a) = a ^ k) {a : F} (ha : a ≠ 0) : χ a = 1 ↔ ∃ x : F, x ^ 3 = a := by
  rw [← pow_cube_iff hk ha, ← hχ, ← map_one f]
  exact ⟨congrArg f, roots_reduce_injective f hζ hfζ (cubicChar_value_cube χ hχ3 ha) (one_pow 3)⟩

private lemma inert_jacobi {F : Type*} [Field F] [Fintype F] (q : ℕ) (hq : q.Prime)
    (hq3 : q % 3 = 2) [CharP F q] (hF : Fintype.card F = q ^ 2)
    (χ : MulChar F (𝓞 K)) (hχ3 : χ ^ 3 = 1) (hχ1 : χ ≠ 1) :
    jacobiSum χ χ = q := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hJ : jacobiSum (χ ^ 2) (χ ^ 2) = jacobiSum χ χ := by
    rw [← show χ ^ q = χ ^ 2 by rw [char_pow_mod_three χ hχ3 q, hq3]]
    unfold jacobiSum
    refine Fintype.sum_equiv (frobeniusEquiv F q).toEquiv _ _ fun x ↦ ?_
    simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, frobeniusEquiv_apply, frobenius_def]
    rw [← one_pow q, ← sub_pow_char, one_pow, MulChar.pow_apply' χ hq.ne_zero,
      MulChar.pow_apply' χ hq.ne_zero, ← map_pow, ← map_pow]
  have hχχ : χ * χ ≠ 1 := fun h ↦ hχ1 (by rw [← hχ3, pow_succ, pow_two, h, one_mul])
  let i : 𝓞 K →+* K := algebraMap (𝓞 K) K
  have hi : Function.Injective i := RingOfIntegers.coe_injective
  have hchar : ringChar K ≠ ringChar F := by
    rw [ringChar.eq K 0, ringChar.eq F q]
    exact hq.ne_zero.symm
  have hχK := (MulChar.ringHomComp_ne_one_iff hi).mpr hχ1
  have hχχK : χ.ringHomComp i * χ.ringHomComp i ≠ 1 := by
    rw [← MulChar.ringHomComp_mul]
    exact (MulChar.ringHomComp_ne_one_iff hi).mpr hχχ
  have hJ' := jacobiSum_mul_jacobiSum_inv hchar hχK hχK hχχK
  rw [MulChar.ringHomComp_inv, jacobiSum_ringHomComp, jacobiSum_ringHomComp, ← map_mul,
    ← map_natCast i] at hJ'
  have hJsq := hi hJ'
  rw [← char_square_eq_inv χ hχ3, hJ, hF, Nat.cast_pow] at hJsq
  have hfactor : (jacobiSum χ χ - q) * (jacobiSum χ χ + q) = 0 := by
    linear_combination hJsq
  rcases mul_eq_zero.mp hfactor with h | h
  · exact sub_eq_zero.mp h
  have hj : jacobiSum χ χ = -(q : 𝓞 K) := eq_neg_of_add_eq_zero_left h
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hd : 3 ∣ Fintype.card F - 1 := by
    rw [hF, ← Nat.modEq_zero_iff_dvd]
    change (q ^ 2 - 1) % 3 = 0
    have hq' : q ≡ 2 [MOD 3] := hq3
    have hx := hq'.pow 2
    change q ^ 2 % 3 = 1 at hx
    have hpos : 0 < q ^ 2 := pow_pos hq.pos _
    omega
  obtain ⟨z, _, hz⟩ := exists_jacobiSum_eq_neg_one_add (by decide : 2 < 3) hχ3 hχ3 hd
    hζ.toInteger_isPrimitiveRoot
  have hdiv : hζ.toInteger - 1 ∣ (((q : ℤ) - 1 : ℤ) : 𝓞 K) := by
    refine ⟨-z * (hζ.toInteger - 1), ?_⟩
    rw [hj] at hz
    push_cast
    linear_combination -hz
  have h3 := (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' 3 hζ).mp hdiv
  omega

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma inert_reciprocity {F G : Type*} [Field F] [Fintype F] [Field G]
    {q ℓ : ℕ} [Fact q.Prime] [CharP F ℓ] [CharP G q]
    (hq3 : q % 3 = 2) (hℓ : ℓ.Prime) (hne : ℓ ≠ q) (hF : Fintype.card F = ℓ)
    (f : 𝓞 K →+* G) {ζ lam : 𝓞 K} (hζ : IsPrimitiveRoot ζ 3)
    (hfζ : IsPrimitiveRoot (f ζ) 3)
    (χ : MulChar F (𝓞 K)) (hχ3 : χ ^ 3 = 1) (hχ1 : χ ≠ 1) (hJ : jacobiSum χ χ = -lam) :
    f lam ^ ((q ^ 2 - 1) / 3) = f (χ (q : F)) := by
  have hq : q.Prime := Fact.out
  have hc : ringChar F ≠ q := by rwa [ringChar.eq F ℓ]
  have hqF := CharP.cast_ne_zero_of_ne_of_prime F hq hne
  have hℓG := CharP.cast_ne_zero_of_ne_of_prime G hℓ hne.symm
  have hred (a : F) (ha : a ≠ 0) : f (χ a) = 1 → χ a = 1 := fun h ↦
    roots_reduce_injective f hζ hfζ (cubicChar_value_cube χ hχ3 ha) (one_pow 3)
      (h.trans (map_one f).symm)
  have hg := (cubicGauss hqF f χ hχ3 hχ1 hred hc (by rwa [hF])).2 hq3
  rw [hJ, hF, map_mul, map_neg, map_natCast] at hg
  have hq1 : q - 1 = 3 * (q / 3) + 1 := by omega
  have hk : (q ^ 2 - 1) / 3 = ((q + 1) / 3) * (q - 1) := by
    have hmul : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, show (q + 1) * q = q ^ 2 + q by ring]
      have hle : 1 ≤ q ^ 2 := one_le_pow₀ hq.one_lt.le
      omega
    have h3 : 3 * ((q + 1) / 3) = q + 1 := by omega
    rw [← Nat.mul_div_cancel_left (((q + 1) / 3) * (q - 1)) (by decide : 0 < 3),
      ← mul_assoc, h3, ← hmul]
  have hprimepow : (ℓ : G) ^ (q - 1) = 1 := by
    have hp := ZMod.pow_card_sub_one_eq_one (p := q) (a := (ℓ : ZMod q))
      (fun h ↦ hℓG (by simpa using congrArg (ZMod.castHom (dvd_refl q) G) h))
    simpa using congrArg (ZMod.castHom (dvd_refl q) G) hp
  have hω : f (χ (q : F)) ^ 3 = 1 := by
    rw [← map_pow, cubicChar_value_cube χ hχ3 hqF, map_one]
  have hneg : (-(ℓ : G)) ^ (q - 1) = 1 := by
    have hp := ZMod.pow_card_sub_one_eq_one (p := q) (a := -(ℓ : ZMod q))
      (fun h ↦ hℓG (by simpa using congrArg (ZMod.castHom (dvd_refl q) G) h))
    simpa using congrArg (ZMod.castHom (dvd_refl q) G) hp
  rw [neg_mul, ← mul_neg] at hg
  calc
    f lam ^ ((q ^ 2 - 1) / 3) =
        ((f lam * -(ℓ : G)) ^ ((q + 1) / 3)) ^ (q - 1) := by
      rw [pow_right_comm, mul_pow, hneg, mul_one, ← pow_mul, mul_comm, hk]
    _ = f (χ (q : F)) := by
      rw [hg, mul_pow, hprimepow, mul_one, hq1, pow_succ, pow_mul, hω, one_pow, one_mul]

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma residue_finite (μ : 𝓞 K) (h : (Ideal.span {μ}).absNorm ≠ 0) :
    Finite (𝓞 K ⧸ Ideal.span {μ}) := by
  apply Nat.finite_of_card_ne_zero
  rwa [← Ideal.absNorm_eq_natCard]

private lemma inert_count {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ 3) (lam : 𝓞 K)
    (hlam : (3 : 𝓞 K) ∣ lam - 1) (ℓ : ℕ) (hℓ : ℓ.Prime) (hN : Algebra.norm ℤ lam = ℓ)
    (q : ℕ) (hq : q.Prime) (hq3 : q % 3 = 2)
    {ω : 𝓞 K} (hω : ω ^ 3 = 1) (hres : lam ∣ (q : 𝓞 K) ^ ((ℓ - 1) / 3) - ω) :
    (Nat.card {xy : (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)}) × (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)}) //
      xy.2 ^ 2 + Ideal.Quotient.mk _ lam * xy.2 = xy.1 ^ 3} : ℤ) =
      q ^ 2 + q * Algebra.trace ℤ (𝓞 K) ω := by
  classical
  let F := 𝓞 K ⧸ Ideal.span {lam}
  let G := 𝓞 K ⧸ Ideal.span {(q : 𝓞 K)}
  have := split_maximal lam ℓ hℓ hN
  have := inert_maximal (K := K) q hq hq3
  let : Field F := Ideal.Quotient.field _
  let : Field G := Ideal.Quotient.field _
  have : Finite F := residue_finite lam (by rw [split_absNorm lam ℓ hN]; exact hℓ.ne_zero)
  have : Finite G := residue_finite (q : 𝓞 K)
    (by rw [inert_absNorm]; exact pow_ne_zero _ hq.ne_zero)
  let := Fintype.ofFinite F
  let := Fintype.ofFinite G
  have hF : Fintype.card F = ℓ := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, split_absNorm lam ℓ hN]
  have hG : Fintype.card G = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, inert_absNorm]
  have : Fact q.Prime := ⟨hq⟩
  have : CharP F ℓ := (CharP.charP_iff_prime_eq_zero hℓ).mpr
    (residue_natCast_eq_zero lam ℓ (split_absNorm lam ℓ hN))
  have : CharP G q := (CharP.charP_iff_prime_eq_zero hq).mpr
    (by rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _))
  have hℓ3 := split_mod_three lam hlam ℓ hN
  have hne : ℓ ≠ q := by omega
  let f : 𝓞 K →+* F := Ideal.Quotient.mk _
  let g : 𝓞 K →+* G := Ideal.Quotient.mk _
  have hℓne : ℓ ≠ 3 := by rintro rfl; simp at hℓ3
  have hζF := reduce_primitive f
    (CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_three hℓne) hζ
  have hqne : q ≠ 3 := by rintro rfl; simp at hq3
  have hζG := reduce_primitive g
    (CharP.cast_ne_zero_of_ne_of_prime G Nat.prime_three hqne) hζ
  obtain ⟨φ, hφ3, hφ1, hφ, hJφ⟩ := split_character lam hlam ℓ hℓ hN hζ
  have hφq : φ (q : F) = ω := by
    have hqF := CharP.cast_ne_zero_of_ne_of_prime F hq hne
    apply roots_reduce_injective f hζ hζF (cubicChar_value_cube φ hφ3 hqF) hω
    rw [hφ, ← map_natCast f, ← f.map_pow]
    exact (residue_eq_iff_dvd _ _ _).mpr hres
  have hk : Fintype.card G - 1 = 3 * ((q ^ 2 - 1) / 3) := by
    rw [hG]
    have hmod : q ^ 2 ≡ 2 ^ 2 [MOD 3] := (show q ≡ 2 [MOD 3] from hq3).pow 2
    change q ^ 2 % 3 = 1 at hmod
    have hq2 := hq.two_le
    omega
  obtain ⟨χ, hχ3, hχ1, hχ⟩ := exists_cubicChar g hζ hζG hk
  have hr := inert_reciprocity hq3 hℓ hne hF g hζ hζG φ hφ3 hφ1 hJφ
  rw [hφq] at hr
  have hl0 : g lam ≠ 0 := by
    intro h
    have hq2 : 0 < (q ^ 2 - 1) / 3 := by
      have hq2' : 4 ≤ q ^ 2 := by
        simpa using (Nat.pow_le_pow_left hq.two_le 2)
      omega
    rw [h, zero_pow hq2.ne'] at hr
    have h3 : g ω ^ 3 = 1 := by rw [← map_pow, hω, map_one]
    rw [← hr, zero_pow (by decide : 3 ≠ 0)] at h3
    exact zero_ne_one h3
  have hχlam : χ (g lam) = ω := by
    apply roots_reduce_injective g hζ hζG (cubicChar_value_cube χ hχ3 hl0) hω
    rw [hχ]
    exact hr
  let hker := fun b hb ↦ char_kernel hζ hζG hk χ hχ3 hχ (a := b) hb
  have hcount := residue_point_formula hζG χ hχ3 (fun {b} ↦ hker b) hl0
  rw [hG, hχlam, inert_jacobi q hq hq3 hG χ hχ3 hχ1] at hcount
  have htr : Algebra.trace ℤ (𝓞 K) (ω ^ 2 * (q : 𝓞 K)) =
      (q : ℤ) * Algebra.trace ℤ (𝓞 K) ω := by
    apply Int.cast_injective (α := 𝓞 K)
    push_cast [trace_eq_conj_add]
    rw [map_mul, map_natCast, integralConjugation_cube hω, map_pow, integralConjugation_cube hω]
    have hh : (ω ^ 2) ^ 2 = ω := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_succ, hω, one_mul]
    rw [hh]
    ring
  rw [htr, Nat.cast_pow] at hcount
  exact hcount

private lemma split_gauss_identity {F G : Type*} [Field F] [Fintype F] [Field G]
    {p ℓ : ℕ} [CharP F p] [CharP G ℓ] (hp : p.Prime) (hℓ : ℓ.Prime) (hne : p ≠ ℓ)
    (hℓ3 : ℓ % 3 = 1) (hF : Fintype.card F = p)
    (f : 𝓞 K →+* G) {ζ μ : 𝓞 K} (hζ : IsPrimitiveRoot ζ 3)
    (hfζ : IsPrimitiveRoot (f ζ) 3) (hμN : Algebra.norm ℤ μ = p)
    (χ : MulChar F (𝓞 K)) (hχ3 : χ ^ 3 = 1) (hχ1 : χ ≠ 1) (hJ : jacobiSum χ χ = -μ)
    (φ : MulChar G (𝓞 K)) (hφ3 : φ ^ 3 = 1) (hφ : ∀ a, f (φ a) = a ^ ((ℓ - 1) / 3)) :
    φ (p : G) * φ (f μ) = χ (ℓ : F) ^ 2 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hc : ringChar F ≠ ℓ := by rwa [ringChar.eq F p]
  have hℓF := CharP.cast_ne_zero_of_ne_of_prime F hℓ hne
  have hpG := CharP.cast_ne_zero_of_ne_of_prime G hp hne.symm
  have hred (a : F) (ha : a ≠ 0) : f (χ a) = 1 → χ a = 1 := fun h ↦
    roots_reduce_injective f hζ hfζ (cubicChar_value_cube χ hχ3 ha) (one_pow 3)
      (h.trans (map_one f).symm)
  have hg := (cubicGauss hℓF f χ hχ3 hχ1 hred hc (by rwa [hF])).1 hℓ3
  rw [hJ, hF, map_mul, map_neg, map_natCast, ← hφ, ← map_pow f, neg_eq_neg_one_mul (f μ),
    map_mul φ, map_mul φ, cubicChar_neg_one φ hφ3, one_mul,
    mul_comm (φ (f μ))] at hg
  have hμG : f μ ≠ 0 := by
    intro he
    have hn := congrArg f (norm_eq_conj_mul μ)
    rw [hμN, Int.cast_natCast, map_natCast, map_mul, he, zero_mul] at hn
    exact hpG hn
  apply roots_reduce_injective f hζ hfζ
  · rw [mul_pow, cubicChar_value_cube φ hφ3 hpG, cubicChar_value_cube φ hφ3 hμG, mul_one]
  · rw [← pow_mul, mul_comm, pow_mul, cubicChar_value_cube χ hχ3 hℓF, one_pow]
  exact hg

private lemma split_reciprocity_distinct {F G : Type*} [Field F] [Fintype F] [Field G] [Fintype G]
    {p ℓ : ℕ} [CharP F p] [CharP G ℓ] (hp : p.Prime) (hℓ : ℓ.Prime) (hne : p ≠ ℓ)
    (hp3 : p % 3 = 1) (hℓ3 : ℓ % 3 = 1) (hF : Fintype.card F = p) (hG : Fintype.card G = ℓ)
    (f : 𝓞 K →+* F) (g : 𝓞 K →+* G) {ζ μ lam : 𝓞 K} (hζ : IsPrimitiveRoot ζ 3)
    (hfζ : IsPrimitiveRoot (f ζ) 3) (hgζ : IsPrimitiveRoot (g ζ) 3)
    (hμN : Algebra.norm ℤ μ = p) (hlamN : Algebra.norm ℤ lam = ℓ)
    (χ : MulChar F (𝓞 K)) (hχ3 : χ ^ 3 = 1) (hχ1 : χ ≠ 1)
    (hχ : ∀ a, f (χ a) = a ^ ((p - 1) / 3)) (hJχ : jacobiSum χ χ = -μ)
    (φ : MulChar G (𝓞 K)) (hφ3 : φ ^ 3 = 1) (hφ1 : φ ≠ 1)
    (hφ : ∀ a, g (φ a) = a ^ ((ℓ - 1) / 3)) (hJφ : jacobiSum φ φ = -lam) :
    χ (f lam) = φ (g μ) := by
  have h₁ := split_gauss_identity hp hℓ hne hℓ3 hF g hζ hgζ hμN χ hχ3 hχ1 hJχ φ hφ3 hφ
  have h₂ := split_gauss_identity hℓ hp hne.symm hp3 hG f hζ hfζ hlamN φ hφ3 hφ1 hJφ χ hχ3 hχ
  have hc := cubicChar_value_cube χ hχ3 (CharP.cast_ne_zero_of_ne_of_prime F hℓ hne)
  have hd := cubicChar_value_cube φ hφ3 (CharP.cast_ne_zero_of_ne_of_prime G hp hne.symm)
  calc
    χ (f lam) = χ (ℓ : F) ^ 2 * φ (p : G) ^ 2 := by
      linear_combination (χ (ℓ : F) ^ 2) * h₂ - χ (f lam) * hc
    _ = φ (g μ) := by
      linear_combination (φ (p : G) ^ 2) * (-h₁) + φ (g μ) * hd

private lemma sum_pos_pow {F : Type*} [Field F] [Fintype F] (n : ℕ) (hn : n ≠ 0) :
    (∑ x : F, x ^ n) = if Fintype.card F - 1 ∣ n then -1 else 0 := by
  classical
  let e : Fˣ ↪ F := ⟨Units.val, Units.val_injective⟩
  have he : Finset.univ.map e = (Finset.univ : Finset F).erase 0 := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    refine ⟨?_, fun hx ↦ ⟨Units.mk0 x hx, rfl⟩⟩
    rintro ⟨u, rfl⟩
    exact u.ne_zero
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0), zero_pow hn, add_zero, ← he, Finset.sum_map]
  exact FiniteField.sum_pow_units F n

private lemma sum_cubic_polynomial {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : Fintype.card F - 1 = 3 * k) (hk0 : k ≠ 0) :
    (∑ x : F, x ^ (2 * k) * (1 - x) ^ (2 * k)) = -((-1 : F) ^ k * ((2 * k).choose k : F)) := by
  classical
  have hexp (x : F) : x ^ (2 * k) * (1 - x) ^ (2 * k) =
      ∑ i ∈ Finset.range (2 * k + 1),
        ((-1 : F) ^ i * ((2 * k).choose i : F)) * x ^ (2 * k + i) := by
    rw [sub_eq_add_neg, add_comm, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, pow_add]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hpw (i : ℕ) := sum_pos_pow (F := F) (2 * k + i) (by omega)
  simp_rw [← Finset.mul_sum, hpw, hk]
  rw [Finset.sum_eq_single k]
  · simp only [show 2 * k + k = 3 * k by omega, dvd_refl, ite_true, mul_neg, mul_one]
  · intro i hi hne
    have hki : ¬ 3 * k ∣ 2 * k + i := by
      intro hi'
      obtain ⟨m, hm⟩ := hi'
      have hi := Finset.mem_range.mp hi
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
      have hm2 : m < 2 := by
        by_contra! h
        have hb := Nat.mul_le_mul_left (3 * k) h
        omega
      have : m = 1 := by omega
      rw [this, mul_one] at hm
      omega
    simp [hki]
  · simp [Finset.mem_range, show k < 2 * k + 1 by omega]

private lemma factorial_conjugate_cube {F : Type*} [Field F] [Fintype F]
    {p k : ℕ} (hp : p.Prime) [CharP F p] (hF : Fintype.card F = p) (hk : p - 1 = 3 * k) :
    ∃ x : F, x ^ 3 = (-1 : F) ^ k * ((2 * k).choose k : F) := by
  have : Fact p.Prime := ⟨hp⟩
  let e : ZMod p ≃+* F := ZMod.ringEquiv F hF
  have hc : ((2 * k).choose k : F) * (k.factorial : F) * (k.factorial : F) =
      ((2 * k).factorial : F) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at h
    simpa only [Nat.cast_mul] using congrArg (fun n : ℕ ↦ (n : F)) h
  have hdesc : ((p - 1).descFactorial k : F) = (-1 : F) ^ k * (k.factorial : F) := by
    simpa only [map_natCast, map_mul, map_pow, map_neg, map_one] using
      congrArg e (ZMod.cast_descFactorial (n := k) (p := p) (by omega))
  have hw : ((p - 1).factorial : F) = -1 := by
    simpa only [map_natCast, map_neg, map_one] using congrArg e (ZMod.wilsons_lemma p)
  have hm : ((2 * k).factorial : F) * ((p - 1).descFactorial k : F) = ((p - 1).factorial : F) := by
    have h : (2 * k).factorial * (p - 1).descFactorial k = (p - 1).factorial := by
      rw [← show p - 1 - k = 2 * k by omega]
      exact Nat.factorial_mul_descFactorial (by omega)
    simpa only [Nat.cast_mul] using congrArg (fun n : ℕ ↦ (n : F)) h
  rw [hdesc, hw, ← hc] at hm
  have hf : ((-1 : F) ^ k * ((2 * k).choose k : F)) * (k.factorial : F) ^ 3 = -1 := by
    linear_combination hm
  have h0 : (k.factorial : F) ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 3 ≠ 0), mul_zero] at hf
    exact neg_ne_zero.mpr one_ne_zero hf.symm
  refine ⟨-(k.factorial : F)⁻¹, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 3 h0)
  rw [hf, ← mul_pow, neg_mul, inv_mul_cancel₀ h0]
  norm_num

private lemma cube_of_conjugate_prime {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) [CharP F p] (hF : Fintype.card F = p) (hp3 : p % 3 = 1)
    (f : 𝓞 K →+* F) {μ : 𝓞 K} (χ : MulChar F (𝓞 K)) (hχ3 : χ ^ 3 = 1)
    (hχ : ∀ a, f (χ a) = a ^ ((p - 1) / 3)) (hJ : jacobiSum χ χ = -μ) :
    ∃ x : F, x ^ 3 = f (integralConjugation K μ) := by
  classical
  set k := (p - 1) / 3
  have hk : p - 1 = 3 * k := by omega
  have hk0 : k ≠ 0 := by have := hp.two_le; omega
  have hh := (jacobiSum_ringHomComp χ χ (integralConjugation K).toRingHom).symm
  rw [cubicChar_conj χ hχ3, hJ, map_neg] at hh
  have hs : -(f (integralConjugation K μ)) = ∑ x : F, x ^ (2 * k) * (1 - x) ^ (2 * k) := by
    have h := congrArg f hh
    change f (-(integralConjugation K μ)) = f (jacobiSum (χ ^ 2) (χ ^ 2)) at h
    rw [map_neg, jacobiSum, map_sum] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro a _
    simp only [map_mul, MulChar.pow_apply' χ (by decide : 2 ≠ 0), map_pow, hχ, ← pow_mul,
      mul_comm k 2]
  rw [sum_cubic_polynomial (hF ▸ hk) hk0] at hs
  rw [neg_inj] at hs
  rw [hs]
  exact factorial_conjugate_cube hp hF hk

private lemma integralConjugation_involutive (x : 𝓞 K) :
    integralConjugation K (integralConjugation K x) = x := by
  have h : conjugation K * conjugation K = 1 := by
    unfold conjugation
    rw [← map_mul, show (-1 : (ZMod 3)ˣ) * -1 = 1 by decide, map_one]
  apply RingOfIntegers.coe_injective
  change (conjugation K * conjugation K) (x : K) = x
  rw [h, AlgEquiv.one_apply]

private lemma integralConjugation_norm (x : 𝓞 K) :
    Algebra.norm ℤ (integralConjugation K x) = Algebra.norm ℤ x := by
  apply Int.cast_injective (α := 𝓞 K)
  rw [norm_eq_conj_mul, norm_eq_conj_mul, integralConjugation_involutive, mul_comm]

private lemma primary_unit_eq_one (u : (𝓞 K)ˣ) (hu : (3 : 𝓞 K) ∣ (u : 𝓞 K) - 1) :
    (u : 𝓞 K) = 1 := by
  have hnorm : Algebra.norm ℤ (3 : 𝓞 K) = 9 := by
    apply Int.cast_injective (α := 𝓞 K)
    rw [norm_eq_conj_mul, map_ofNat]
    norm_num
  have hd : (9 : ℤ) ∣ Algebra.norm ℤ ((u : 𝓞 K) - 1) := by
    rw [← hnorm]
    exact map_dvd (Algebra.norm ℤ) hu
  have hpos {x : 𝓞 K} (h₃ : x ^ 3 = 1) (h₁ : x ≠ 1) : Algebra.norm ℤ (x - 1) = 3 := by
    apply Int.cast_injective (α := 𝓞 K)
    rw [norm_eq_conj_mul, map_sub, map_one, integralConjugation_cube h₃]
    push_cast
    linear_combination h₃ - cube_root_sum h₃ h₁
  have hneg {x : 𝓞 K} (h₃ : x ^ 3 = 1) (h₁ : x ≠ 1) : Algebra.norm ℤ (-x - 1) = 1 := by
    apply Int.cast_injective (α := 𝓞 K)
    rw [norm_eq_conj_mul, map_sub, map_neg, map_one, integralConjugation_cube h₃]
    push_cast
    linear_combination h₃ + cube_root_sum h₃ h₁
  have hneg1 : Algebra.norm ℤ (-1 - 1 : 𝓞 K) = 4 := by
    apply Int.cast_injective (α := 𝓞 K)
    rw [norm_eq_conj_mul, map_sub, map_neg, map_one]
    norm_num
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  let z := hζ.toInteger
  have hz := hζ.toInteger_isPrimitiveRoot
  have hz1 : z ≠ 1 := hz.ne_one (by decide)
  have hz2 : z ^ 2 ≠ 1 := fun h ↦ by
    have := hz.pow_eq_one_iff_dvd 2 |>.mp h
    omega
  have hz23 : (z ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hmem := IsCyclotomicExtension.Rat.Three.Units.mem hζ u
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals
    simp only [Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hd
    change (9 : ℤ) ∣ _ at hd
    first
    | rw [hneg1] at hd
    | rw [hpos hz.pow_eq_one hz1] at hd
    | rw [hneg hz.pow_eq_one hz1] at hd
    | rw [hpos hz23 hz2] at hd
    | rw [hneg hz23 hz2] at hd
    omega

private lemma primary_eq_of_dvd {x y : 𝓞 K} (hx : (3 : 𝓞 K) ∣ x - 1)
    (hy : (3 : 𝓞 K) ∣ y - 1) (hn : Algebra.norm ℤ x = Algebra.norm ℤ y)
    (hn0 : Algebra.norm ℤ x ≠ 0) (hd : x ∣ y) : y = x := by
  obtain ⟨w, rfl⟩ := hd
  rw [map_mul] at hn
  have hn' : Algebra.norm ℤ w = 1 := by
    apply mul_left_cancel₀ hn0
    simpa only [mul_one] using hn.symm
  have hwu : IsUnit w := by
    apply isUnit_of_dvd_one
    refine ⟨integralConjugation K w, ?_⟩
    have h := norm_eq_conj_mul w
    simpa only [hn', Int.cast_one] using h
  have hwprim : (3 : 𝓞 K) ∣ w - 1 := by
    rw [show w - 1 = (x * w - 1) - (x - 1) * w by ring]
    exact dvd_sub hy (dvd_mul_of_dvd_left hx w)
  have hw1 : w = 1 := by
    rw [← hwu.unit_spec]
    exact primary_unit_eq_one hwu.unit (by simpa only [hwu.unit_spec] using hwprim)
  rw [hw1, mul_one]

private lemma split_count {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ 3) (lam : 𝓞 K)
    (hlam : (3 : 𝓞 K) ∣ lam - 1) (ℓ : ℕ) (hℓ : ℓ.Prime) (hlamN : Algebra.norm ℤ lam = ℓ)
    (μ : 𝓞 K) (hμ : (3 : 𝓞 K) ∣ μ - 1) (p : ℕ) (hp : p.Prime)
    (hμN : Algebra.norm ℤ μ = p) (hne : μ ≠ lam)
    {ω : 𝓞 K} (hω : ω ^ 3 = 1) (hres : lam ∣ μ ^ ((ℓ - 1) / 3) - ω) :
    (Nat.card {xy : (𝓞 K ⧸ Ideal.span {μ}) × (𝓞 K ⧸ Ideal.span {μ}) //
      xy.2 ^ 2 + Ideal.Quotient.mk _ lam * xy.2 = xy.1 ^ 3} : ℤ) =
      p - Algebra.trace ℤ (𝓞 K) (ω ^ 2 * μ) := by
  classical
  let F := 𝓞 K ⧸ Ideal.span {μ}
  let G := 𝓞 K ⧸ Ideal.span {lam}
  have := split_maximal μ p hp hμN
  have := split_maximal lam ℓ hℓ hlamN
  let : Field F := Ideal.Quotient.field _
  let : Field G := Ideal.Quotient.field _
  have : Finite F := residue_finite μ (by rw [split_absNorm μ p hμN]; exact hp.ne_zero)
  have : Finite G := residue_finite lam (by rw [split_absNorm lam ℓ hlamN]; exact hℓ.ne_zero)
  let := Fintype.ofFinite F
  let := Fintype.ofFinite G
  have hF : Fintype.card F = p := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, split_absNorm μ p hμN]
  have hG : Fintype.card G = ℓ := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, split_absNorm lam ℓ hlamN]
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr
    (residue_natCast_eq_zero μ p (split_absNorm μ p hμN))
  have : CharP G ℓ := (CharP.charP_iff_prime_eq_zero hℓ).mpr
    (residue_natCast_eq_zero lam ℓ (split_absNorm lam ℓ hlamN))
  have hp3 := split_mod_three μ hμ p hμN
  have hℓ3 := split_mod_three lam hlam ℓ hlamN
  have hpne : p ≠ 3 := by rintro rfl; simp at hp3
  have hℓne : ℓ ≠ 3 := by rintro rfl; simp at hℓ3
  let f : 𝓞 K →+* F := Ideal.Quotient.mk _
  let g : 𝓞 K →+* G := Ideal.Quotient.mk _
  have hfζ := reduce_primitive f (CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_three hpne) hζ
  have hgζ := reduce_primitive g (CharP.cast_ne_zero_of_ne_of_prime G Nat.prime_three hℓne) hζ
  obtain ⟨χ, hχ3, hχ1, hχ, hJχ⟩ := split_character μ hμ p hp hμN hζ
  obtain ⟨φ, hφ3, hφ1, hφ, hJφ⟩ := split_character lam hlam ℓ hℓ hlamN hζ
  have hgω : g ω ^ 3 = 1 := by rw [← map_pow, hω, map_one]
  have hmG : g μ ≠ 0 := by
    intro he
    have hr := (residue_eq_iff_dvd _ _ _).mpr hres
    change g (μ ^ ((ℓ - 1) / 3)) = g ω at hr
    have hk0 : (ℓ - 1) / 3 ≠ 0 := by have := hℓ.two_le; omega
    rw [map_pow, he, zero_pow hk0] at hr
    rw [← hr, zero_pow (by decide : 3 ≠ 0)] at hgω
    exact zero_ne_one hgω
  have hlF : f lam ≠ 0 := by
    intro he
    have hdiv : μ ∣ lam := by
      rw [← sub_zero lam, ← residue_eq_iff_dvd μ lam 0]
      exact he.trans (map_zero f).symm
    have hdiv' := map_dvd (Algebra.norm ℤ) hdiv
    rw [hμN, hlamN] at hdiv'
    have hd : p ∣ ℓ := by exact_mod_cast hdiv'
    have heq := (Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd
    apply hne
    symm
    exact primary_eq_of_dvd hμ hlam (by rw [hμN, hlamN, heq])
      (by rw [hμN]; exact_mod_cast hp.ne_zero) hdiv
  have hkF : Fintype.card F - 1 = 3 * ((p - 1) / 3) := by rw [hF]; omega
  have hkG : Fintype.card G - 1 = 3 * ((ℓ - 1) / 3) := by rw [hG]; omega
  have hkerF (a : F) (ha : a ≠ 0) := char_kernel hζ hfζ hkF χ hχ3 hχ ha
  have hkerG (a : G) (ha : a ≠ 0) := char_kernel hζ hgζ hkG φ hφ3 hφ ha
  have hφμ : φ (g μ) = ω := by
    apply roots_reduce_injective g hζ hgζ (cubicChar_value_cube φ hφ3 hmG) hω
    rw [hφ, ← map_pow]
    exact (residue_eq_iff_dvd _ _ _).mpr hres
  have hrec : χ (f lam) = φ (g μ) := by
    by_cases hpℓ : p = ℓ
    · -- If the norms agree, the nonzero residue of μ forces λ to be its conjugate.
      have hgNorm := congrArg g (norm_eq_conj_mul μ)
      rw [hμN, Int.cast_natCast, map_natCast, hpℓ, CharP.cast_eq_zero G ℓ, map_mul] at hgNorm
      have hgConj := (mul_eq_zero.mp hgNorm.symm).resolve_left hmG
      have hd : lam ∣ integralConjugation K μ := by
        rw [← sub_zero (integralConjugation K μ), ← residue_eq_iff_dvd lam _ 0]
        exact hgConj.trans (map_zero g).symm
      have he : integralConjugation K μ = lam :=
        primary_eq_of_dvd hlam (integralConjugation_primary hμ)
          (by rw [integralConjugation_norm, hμN, hlamN, hpℓ])
          (by rw [hlamN]; exact_mod_cast hℓ.ne_zero) hd
      have he' : integralConjugation K lam = μ := by
        rw [← he, integralConjugation_involutive]
      have hχlam : χ (f lam) = 1 := by
        apply (hkerF _ hlF).mpr
        rw [← he]
        exact cube_of_conjugate_prime hp hF hp3 f χ hχ3 hχ hJχ
      have hφμ' : φ (g μ) = 1 := by
        apply (hkerG _ hmG).mpr
        rw [← he']
        exact cube_of_conjugate_prime hℓ hG hℓ3 g φ hφ3 hφ hJφ
      exact hχlam.trans hφμ'.symm
    · exact split_reciprocity_distinct hp hℓ hpℓ hp3 hℓ3 hF hG f g hζ hfζ hgζ hμN hlamN
        χ hχ3 hχ1 hχ hJχ φ hφ3 hφ1 hφ hJφ
  have hcount := residue_point_formula hfζ χ hχ3 (fun {a} ↦ hkerF a) hlF
  rw [hF, hrec, hφμ, hJχ, mul_neg, map_neg, ← sub_eq_add_neg] at hcount
  exact hcount

end Eisenstein

end Helpers

/-- **Point counts of $y^2 + \lambda y = x^3$ modulo primes of $\mathbb{Z}[\zeta_3]$.** Let $K$
be the cyclotomic field generated by a primitive cube root of unity, with ring of integers
$\mathcal{O}_K$, let $\zeta \in \mathcal{O}_K$ be a primitive cube root of unity, and write $N$
and $\mathrm{Tr}$ for the norm and trace from $\mathcal{O}_K$ to $\mathbb{Z}$. Let
$\lambda \in \mathcal{O}_K$ satisfy $\lambda \equiv 1 \pmod 3$ with $N\lambda = \ell$ a prime. For
a principal ideal $I$ of $\mathcal{O}_K$, let $n(I)$ be the number of pairs
$(x, y) \in (\mathcal{O}_K/I)^2$ with $y^2 + \lambda y = x^3$. Then:
(d) if $\mu \in \mathcal{O}_K$ with $\mu \ne \lambda$ and $\mu \equiv 1 \pmod 3$ has prime norm
$N\mu = p$, and $\omega \in \{1, \zeta, \zeta^2\}$ satisfies
$\mu^{(\ell-1)/3} \equiv \omega \pmod \lambda$, then
$n((\mu)) + 1 = p + 1 - \mathrm{Tr}(\omega^2\mu)$;
(e) if $q$ is a prime with $q \equiv 2 \pmod 3$, and $\omega \in \{1, \zeta, \zeta^2\}$ satisfies
$q^{(\ell-1)/3} \equiv \omega \pmod \lambda$, then $n((q)) + 1 = q^2 + 1 + q\,\mathrm{Tr}(\omega)$.

The curve $y^2 + \lambda y = x^3$ is a global minimal model of
$E_\lambda : y^2 = x^3 + \lambda^2/4$, and $\mathcal{O}_K/(\mu) \cong \mathbb{F}_p$,
$\mathcal{O}_K/(q) \cong \mathbb{F}_{q^2}$, so $n + 1$ counts the points of $E_\lambda$ over these
fields, including the point at infinity. With $\chi_\lambda(a) = \omega$ the cubic residue symbol
$(a/\lambda)_3$, the right-hand sides are
$p + 1 - (\chi_\lambda(\mu)\bar\mu + \overline{\chi_\lambda(\mu)\bar\mu})$ and
$q^2 + 1 + q(\chi_\lambda(q) + \overline{\chi_\lambda(q)})$.

Source: Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 14 (`integers-2026-A112-lem-14`), parts (d), (e). -/
public theorem eisensteinTwist_card_points (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] (ζ : 𝓞 K) (hζ : IsPrimitiveRoot ζ 3) (lam : 𝓞 K)
    (hlam : (3 : 𝓞 K) ∣ lam - 1) (ℓ : ℕ) (hℓ : ℓ.Prime) (hN : Algebra.norm ℤ lam = ℓ) :
    (∀ (μ : 𝓞 K) (p : ℕ), (3 : 𝓞 K) ∣ μ - 1 → p.Prime → Algebra.norm ℤ μ = p → μ ≠ lam →
      ∀ ω ∈ ({1, ζ, ζ ^ 2} : Set (𝓞 K)), lam ∣ μ ^ ((ℓ - 1) / 3) - ω →
        (Nat.card {xy : (𝓞 K ⧸ Ideal.span {μ}) × (𝓞 K ⧸ Ideal.span {μ}) //
          xy.2 ^ 2 + Ideal.Quotient.mk _ lam * xy.2 = xy.1 ^ 3} : ℤ) + 1 =
          p + 1 - Algebra.trace ℤ (𝓞 K) (ω ^ 2 * μ)) ∧
    (∀ q : ℕ, q.Prime → q % 3 = 2 →
      ∀ ω ∈ ({1, ζ, ζ ^ 2} : Set (𝓞 K)), lam ∣ (q : 𝓞 K) ^ ((ℓ - 1) / 3) - ω →
        (Nat.card {xy : (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)}) × (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)}) //
          xy.2 ^ 2 + Ideal.Quotient.mk _ lam * xy.2 = xy.1 ^ 3} : ℤ) + 1 =
          q ^ 2 + 1 + q * Algebra.trace ℤ (𝓞 K) ω)
    := by
  constructor
  · intro μ p hμ hp hNp hne ω hω hres
    rw [split_count hζ lam hlam ℓ hℓ hN μ hμ p hp hNp hne (root_of_mem hζ hω) hres]
    ring
  · intro q hq hq3 ω hω hres
    rw [inert_count hζ lam hlam ℓ hℓ hN q hq hq3 (root_of_mem hζ hω) hres]
    ring

end

end MetaMathlibExt
