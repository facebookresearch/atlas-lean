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

import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.Wilson

/-!
# Cubic reciprocity

* `MetaMathlibExt.cubicResidueSymbol_reciprocity` is cubic reciprocity for primary prime
  generators in the ring of integers of the third cyclotomic field.
-/

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry10bEuleriansymmetry NumberField

section Helpers

open Finset

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

private noncomputable def cubicConjAlg : K ≃ₐ[ℚ] K :=
  (IsCyclotomicExtension.autEquivPow K
    (Polynomial.cyclotomic.irreducible_rat (n := 3) (by decide))).symm (-1)

private noncomputable def cubicConj : 𝓞 K ≃+* 𝓞 K :=
  RingOfIntegers.mapRingEquiv (cubicConjAlg (K := K)).toRingEquiv

private lemma cubicConjAlg_root {x : K} (hx : x ^ 3 = 1) :
    cubicConjAlg x = x ^ 2 := by
  rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one K
    (Polynomial.cyclotomic.irreducible_rat (by decide)) _ hx, cubicConjAlg,
    MulEquiv.apply_symm_apply]
  rfl

private lemma cubicConj_root {x : 𝓞 K} (hx : x ^ 3 = 1) : cubicConj x = x ^ 2 := by
  apply RingOfIntegers.coe_injective
  rw [map_pow]
  apply cubicConjAlg_root
  rw [← map_pow, hx, map_one]

private lemma cubicDegree : Module.finrank ℚ K = 2 := by
  rw [IsCyclotomicExtension.finrank (n := 3) K
    (Polynomial.cyclotomic.irreducible_rat (by decide))]
  decide

private lemma cubicNorm (a : 𝓞 K) : (Algebra.norm ℤ a : 𝓞 K) = a * cubicConj a := by
  classical
  have := IsCyclotomicExtension.isGalois {3} ℚ K
  have hne : (1 : K ≃ₐ[ℚ] K) ≠ cubicConjAlg := by
    intro h
    let t := IsCyclotomicExtension.zeta 3 ℚ K
    have ht := IsCyclotomicExtension.zeta_spec 3 ℚ K
    have e : t ^ 1 = t ^ 2 := by simpa [← h] using cubicConjAlg_root ht.pow_eq_one
    have := ht.pow_inj (by decide) (by decide) e
    omega
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, cubicDegree]
  have huniv : (univ : Finset (K ≃ₐ[ℚ] K)) = {1, cubicConjAlg} :=
    (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcard, card_pair hne])).symm
  have h := Algebra.norm_eq_prod_automorphisms ℚ (a : K)
  rw [huniv, prod_pair hne, AlgEquiv.one_apply, ← Algebra.coe_norm_int] at h
  apply RingOfIntegers.coe_injective
  simpa [cubicConj, RingOfIntegers.mapRingEquiv_apply] using h

private lemma cubicConj_cubicConj (a : 𝓞 K) : cubicConj (cubicConj a) = a := by
  by_cases h : a = 0
  · simp [h]
  have e := congrArg (cubicConj (K := K)) (cubicNorm a)
  rw [map_intCast, map_mul, cubicNorm, mul_comm a] at e
  exact (mul_left_cancel₀ (fun hz ↦ h (cubicConj.injective (hz.trans (map_zero _).symm))) e).symm

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma cubeRootRelation {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ 3) :
    ζ ^ 2 + ζ + 1 = 0 := by
  have h : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ.pow_eq_one
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by decide)))

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma normUnit {a : 𝓞 K} (h : (Algebra.norm ℤ a).natAbs = 1) : IsUnit a := by
  rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_eq_one_iff,
    Ideal.span_singleton_eq_top] at h
  exact h

private lemma unitEqNegOne {u : 𝓞 K} (hu : IsUnit u)
    (h : ((IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger - 1) ^ 2 ∣ u + 1) :
    u = -1 := by
  let ht := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hcong : (ht.toInteger - 1) ^ 2 ∣ (↑hu.unit - ((-1 : ℤ) : 𝓞 K)) := by
    simpa [ht, hu.unit_spec] using h
  rcases IsCyclotomicExtension.Rat.Three.eq_one_or_neg_one_of_unit_of_congruent ht hu.unit
      ⟨-1, hcong⟩ with he | he
  · have htwo : ht.toInteger - 1 ∣ ((2 : ℤ) : 𝓞 K) := by
      apply (dvd_pow_self _ two_ne_zero).trans
      simpa [he, ← one_add_one_eq_two] using hcong
    have := (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' 3 ht).mp htwo
    norm_num at this
  · calc
      u = (↑hu.unit : 𝓞 K) := hu.unit_spec.symm
      _ = -1 := by rw [he]; rfl

private lemma cubicRootSubOneSqDvdThree :
    ((IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger - 1) ^ 2 ∣ (3 : 𝓞 K) := by
  let t := (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger
  change (t - 1) ^ 2 ∣ 3
  have ht := (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger_isPrimitiveRoot
  refine ⟨-t ^ 2, ?_⟩
  linear_combination t ^ 2 * cubeRootRelation ht - 3 * ht.pow_eq_one

private abbrev residueIdeal (a : 𝓞 K) : Ideal (𝓞 K) := Ideal.span {a}

private abbrev Residue (a : 𝓞 K) := 𝓞 K ⧸ residueIdeal a

private abbrev red (a : 𝓞 K) : 𝓞 K →+* Residue a := Ideal.Quotient.mk _

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma red_zero_iff (a x : 𝓞 K) : red a x = 0 ↔ a ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma red_eq_iff (a x y : 𝓞 K) : red a x = red a y ↔ a ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, red_zero_iff]

private instance residueMaximal (a : 𝓞 K) [ha : Fact (Prime a)] :
    (residueIdeal a).IsMaximal :=
  ((Ideal.span_singleton_prime ha.out.ne_zero).mpr ha.out).isMaximal
    (by simpa using ha.out.ne_zero)

private noncomputable instance residueField (a : 𝓞 K) [Fact (Prime a)] :
    Field (Residue a) := Ideal.Quotient.field _

private instance residueFinite (a : 𝓞 K) [ha : Fact (Prime a)] : Finite (Residue a) :=
  Ring.HasFiniteQuotients.finiteQuotient (by simpa using ha.out.ne_zero)

private noncomputable instance residueFintype (a : 𝓞 K) [Fact (Prime a)] :
    Fintype (Residue a) := Fintype.ofFinite _

private noncomputable abbrev absN (a : 𝓞 K) : ℕ := (Algebra.norm ℤ a).natAbs

private noncomputable abbrev cubicExp (a : 𝓞 K) : ℕ := (absN a - 1) / 3

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma card_residue (a : 𝓞 K) [Fact (Prime a)] : Fintype.card (Residue a) = absN a := by
  rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, Ideal.absNorm_span_singleton]

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma red_primitive {a ζ : 𝓞 K} [Fact (Prime a)] (ha : (3 : 𝓞 K) ∣ a - 1)
    (hζ : IsPrimitiveRoot ζ 3) : IsPrimitiveRoot (red a ζ) 3 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply orderOf_eq_prime
  · rw [← map_pow, hζ.pow_eq_one, map_one]
  · intro e
    have h : red a (a - 1) = -1 := by simp [(red_zero_iff a a).mpr dvd_rfl]
    obtain ⟨z, hz⟩ := ha
    have h3 : red a (3 : 𝓞 K) = 0 := by
      have hsum := congrArg (red a) (cubeRootRelation hζ)
      simp only [map_add, map_pow, map_one, map_zero, e, one_pow] at hsum
      norm_num at hsum ⊢
      exact hsum
    rw [hz, map_mul, h3, zero_mul] at h
    exact one_ne_zero (neg_eq_zero.mp h.symm)

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma exp_spec {a ζ : 𝓞 K} [Fact (Prime a)] (ha : (3 : 𝓞 K) ∣ a - 1)
    (hζ : IsPrimitiveRoot ζ 3) : 0 < cubicExp a ∧ 3 * cubicExp a = absN a - 1 := by
  have h := orderOf_dvd_of_pow_eq_one
    (FiniteField.pow_card_sub_one_eq_one (red a ζ)
      ((red_primitive ha hζ).ne_zero (by decide)))
  rw [← (red_primitive ha hζ).eq_orderOf, card_residue] at h
  have hc : 1 < absN a := by rw [← card_residue]; exact Fintype.one_lt_card
  change 0 < (absN a - 1) / 3 ∧ 3 * ((absN a - 1) / 3) = absN a - 1
  have he := Nat.mul_div_cancel' h
  exact ⟨by omega, he⟩

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma red_inj_cubic {a ζ x y : 𝓞 K} [Fact (Prime a)]
    (ha : (3 : 𝓞 K) ∣ a - 1) (hζ : IsPrimitiveRoot ζ 3)
    (hx : x ^ 3 = 1 ∨ x = 0) (hy : y ^ 3 = 1 ∨ y = 0) (hxy : red a x = red a y) :
    x = y := by
  have hn {z : 𝓞 K} (hz : z ^ 3 = 1) : red a z ≠ 0 := by
    have h := congrArg (red a) hz
    rw [map_pow, map_one] at h
    exact fun e ↦ by simp [e] at h
  rcases hx with hx | rfl <;> rcases hy with hy | rfl
  · obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
    obtain ⟨j, hj, rfl⟩ := hζ.eq_pow_of_pow_eq_one hy
    rw [map_pow, map_pow] at hxy
    rw [(red_primitive ha hζ).pow_inj hi hj hxy]
  · exact (hn hx (hxy.trans (map_zero _))).elim
  · exact (hn hy (hxy.symm.trans (map_zero _))).elim
  · rfl

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma exists_cubicLift {a ζ : 𝓞 K} [Fact (Prime a)] (ha : (3 : 𝓞 K) ∣ a - 1)
    (hζ : IsPrimitiveRoot ζ 3) (x : Residue a) :
    ∃ y : 𝓞 K, (y ^ 3 = 1 ∨ y = 0) ∧ red a y = x ^ cubicExp a := by
  obtain ⟨hk, h3k⟩ := exp_spec ha hζ
  by_cases hx : x = 0
  · exact ⟨0, Or.inr rfl, by simp [hx, hk.ne']⟩
  have h : (x ^ cubicExp a) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, h3k, ← card_residue]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  obtain ⟨i, _, hi⟩ := (red_primitive ha hζ).eq_pow_of_pow_eq_one h
  exact ⟨ζ ^ i, Or.inl (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]),
    (map_pow _ _ _).trans hi⟩

private noncomputable def cubicChar {a ζ : 𝓞 K} [Fact (Prime a)] (ha : (3 : 𝓞 K) ∣ a - 1)
    (hζ : IsPrimitiveRoot ζ 3) : MulChar (Residue a) (𝓞 K) where
  toFun x := (exists_cubicLift ha hζ x).choose
  map_one' := red_inj_cubic ha hζ (exists_cubicLift ha hζ 1).choose_spec.1
    (Or.inl (one_pow _)) (by rw [(exists_cubicLift ha hζ 1).choose_spec.2, one_pow, map_one])
  map_mul' x y := by
    have hx := (exists_cubicLift ha hζ x).choose_spec
    have hy := (exists_cubicLift ha hζ y).choose_spec
    have hxy := (exists_cubicLift ha hζ (x * y)).choose_spec
    refine red_inj_cubic ha hζ hxy.1 ?_ (by rw [hxy.2, map_mul, hx.2, hy.2, mul_pow])
    rcases hx.1 with h | h <;> rcases hy.1 with h' | h'
    · exact Or.inl (by rw [mul_pow, h, h', mul_one])
    · exact Or.inr (by rw [h', mul_zero])
    · exact Or.inr (by rw [h, zero_mul])
    · exact Or.inr (by rw [h, zero_mul])
  map_nonunit' x hx := by
    have h : x = 0 := by simpa [isUnit_iff_ne_zero] using hx
    exact red_inj_cubic ha hζ (exists_cubicLift ha hζ x).choose_spec.1 (Or.inr rfl)
      (by rw [(exists_cubicLift ha hζ x).choose_spec.2, h,
        zero_pow (exp_spec ha hζ).1.ne', map_zero])

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma cubicChar_red {a ζ : 𝓞 K} [Fact (Prime a)] (ha : (3 : 𝓞 K) ∣ a - 1)
    (hζ : IsPrimitiveRoot ζ 3) (x : Residue a) :
    red a (cubicChar ha hζ x) = x ^ cubicExp a :=
  (exists_cubicLift ha hζ x).choose_spec.2

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma cubicChar_cube {a ζ : 𝓞 K} [Fact (Prime a)] (ha : (3 : 𝓞 K) ∣ a - 1)
    (hζ : IsPrimitiveRoot ζ 3) {x : Residue a} (hx : x ≠ 0) : cubicChar ha hζ x ^ 3 = 1 :=
  (exists_cubicLift ha hζ x).choose_spec.1.resolve_right (IsUnit.ne_zero
    (hx.isUnit.map (cubicChar ha hζ)))

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma cubicChar_pow {a ζ : 𝓞 K} [Fact (Prime a)] (ha : (3 : 𝓞 K) ∣ a - 1)
    (hζ : IsPrimitiveRoot ζ 3) : cubicChar ha hζ ^ 3 = 1 := by
  refine MulChar.ext fun x ↦ ?_
  rw [MulChar.pow_apply' _ (by decide), MulChar.one_apply_coe]
  exact cubicChar_cube ha hζ x.ne_zero

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma cubicChar_ne_one {a ζ : 𝓞 K} [Fact (Prime a)] (ha : (3 : 𝓞 K) ∣ a - 1)
    (hζ : IsPrimitiveRoot ζ 3) : cubicChar ha hζ ≠ 1 := by
  classical
  intro h
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (Residue a)ˣ)
  have he := cubicChar_red ha hζ (x : Residue a)
  rw [h, MulChar.one_apply_coe, map_one] at he
  have hd := orderOf_dvd_of_pow_eq_one (Units.ext he.symm : x ^ cubicExp a = 1)
  rw [hx, Nat.card_eq_fintype_card, Fintype.card_units, card_residue] at hd
  obtain ⟨hk, h3k⟩ := exp_spec ha hζ
  have := Nat.le_of_dvd hk hd
  omega

private lemma sum_pow_mul_one_sub_pow {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    (∑ x : F, x ^ m * (1 - x) ^ m) =
      ∑ i ∈ range (m + 1), ((-1 : F) ^ i * (m.choose i : F)) * ∑ x : F, x ^ (m + i) := by
  classical
  calc
    _ = ∑ x : F, ∑ i ∈ range (m + 1), ((-1 : F) ^ i * (m.choose i : F)) * x ^ (m + i) := by
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sub_eq_add_neg, add_comm, add_pow, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [one_pow, mul_one, neg_pow, pow_add]
      ring
    _ = _ := by rw [sum_comm]; simp_rw [mul_sum]

private lemma char_neg_one {F R : Type*} [Field F] [CommRing R] (χ : MulChar F R)
    (hχ : χ ^ 3 = 1) : χ (-1) = 1 := by
  have h₂ : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  have h₃ : χ (-1) ^ 3 = 1 := by
    rw [← MulChar.pow_apply' _ (by decide), hχ, MulChar.one_apply (isUnit_one.neg)]
  rw [pow_succ, h₂, one_mul] at h₃
  exact h₃

private lemma cubicJacobi {a ζ : 𝓞 K} [Fact (Prime a)] (ha : (3 : 𝓞 K) ∣ a - 1)
    (hζ : IsPrimitiveRoot ζ 3) :
    jacobiSum (cubicChar ha hζ) (cubicChar ha hζ) = -a ∧ Algebra.norm ℤ a = absN a := by
  classical
  let χ := cubicChar ha hζ
  have hχ : χ ≠ 1 := cubicChar_ne_one ha hζ
  have hχ₃ : χ ^ 3 = 1 := cubicChar_pow ha hζ
  have hχ₂ : χ * χ ≠ 1 := by
    intro h
    apply hχ
    rw [← hχ₃, pow_succ, pow_two, h, one_mul]
  have hinv : χ⁻¹ = χ ^ 2 :=
    (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hχ₃])).symm
  have hconj : χ.ringHomComp (cubicConj (K := K)).toRingHom = χ⁻¹ := by
    refine MulChar.ext fun x ↦ ?_
    rw [MulChar.ringHomComp_apply, hinv, MulChar.pow_apply' _ (by decide)]
    exact cubicConj_root (cubicChar_cube ha hζ x.ne_zero)
  let J := jacobiSum χ χ
  -- Conjugation inverts the character, so the two conjugate Jacobi sums multiply to the norm.
  have hJnorm : J * cubicConj J = (absN a : 𝓞 K) := by
    let f := algebraMap (𝓞 K) K
    have hf : Function.Injective f := RingOfIntegers.coe_injective
    have hK₁ : χ.ringHomComp f ≠ 1 := (MulChar.ringHomComp_ne_one_iff hf).mpr hχ
    have hK₂ : χ.ringHomComp f * χ.ringHomComp f ≠ 1 := by
      rw [← MulChar.ringHomComp_mul]
      exact (MulChar.ringHomComp_ne_one_iff hf).mpr hχ₂
    have hc : ringChar K ≠ ringChar (Residue a) := by
      rw [ringChar.eq_zero]
      exact (CharP.ringChar_ne_zero_of_finite (Residue a)).symm
    have e := jacobiSum_mul_jacobiSum_inv hc hK₁ hK₁ hK₂
    rw [MulChar.ringHomComp_inv, jacobiSum_ringHomComp, jacobiSum_ringHomComp, card_residue,
      ← map_mul, ← hconj, jacobiSum_ringHomComp] at e
    apply hf
    rw [map_natCast]
    exact e
  have hN : Algebra.norm ℤ J = (absN a : ℤ) := by
    exact Int.cast_injective (by rw [cubicNorm, hJnorm, Int.cast_natCast])
  -- Modulo the prime, the Euler powers in the sum have total degree below the field size minus one.
  have hdiv : a ∣ J := by
    apply (red_zero_iff a J).mp
    simp only [J, jacobiSum, map_sum, map_mul, χ, cubicChar_red]
    rw [sum_pow_mul_one_sub_pow]
    apply sum_eq_zero
    intro i hi
    rw [FiniteField.sum_pow_lt_card_sub_one _ _ (by
      rw [card_residue]
      have := (exp_spec ha hζ).2
      have := (exp_spec ha hζ).1
      have := mem_range.mp hi
      omega), mul_zero]
  obtain ⟨u, hu⟩ := hdiv
  have huUnit : IsUnit u := by
    apply normUnit
    have e := congrArg Int.natAbs hN
    rw [hu, map_mul, Int.natAbs_mul, Int.natAbs_natCast] at e
    have hpos : 0 < (Algebra.norm ℤ a).natAbs := by
      change 0 < absN a
      rw [← card_residue]
      exact Fintype.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (e.trans (mul_one _).symm)
  -- The congruence modulo the square of the ramified prime fixes the unit factor.
  let ht := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hJ₁ : (ht.toInteger - 1) ^ 2 ∣ J + 1 := by
    obtain ⟨z, -, hz⟩ := exists_jacobiSum_eq_neg_one_add (n := 3) (by decide) hχ₃ hχ₃
      (by rw [card_residue]; have := (exp_spec ha hζ).2; omega) ht.toInteger_isPrimitiveRoot
    refine ⟨z, ?_⟩
    dsimp only [J]
    rw [hz]
    ring
  have hu₁ : (ht.toInteger - 1) ^ 2 ∣ u + 1 := by
    rw [show u + 1 = (J + 1) - (a - 1) * u by rw [hu]; ring]
    exact dvd_sub hJ₁ (dvd_mul_of_dvd_left (cubicRootSubOneSqDvdThree.trans ha) _)
  have hJa : J = -a := by rw [hu, unitEqNegOne huUnit hu₁, mul_neg_one]
  refine ⟨hJa, ?_⟩
  have hprod : a * cubicConj a = (absN a : 𝓞 K) := by
    simpa [hJa] using hJnorm
  exact Int.cast_injective (by rw [cubicNorm, hprod, Int.cast_natCast])

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma absN_eq_pow_char (a : 𝓞 K) [Fact (Prime a)] :
    ∃ n : ℕ+, Nat.Prime (ringChar (Residue a)) ∧ absN a = ringChar (Residue a) ^ (n : ℕ) := by
  simpa only [card_residue] using FiniteField.card (Residue a) (ringChar (Residue a))

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma cast_absN_ne_zero {a b : 𝓞 K} [Fact (Prime a)] [Fact (Prime b)]
    (h : ringChar (Residue a) ≠ ringChar (Residue b)) : (absN b : Residue a) ≠ 0 := by
  obtain ⟨n, hp, he⟩ := absN_eq_pow_char b
  intro hz
  rw [he, CharP.cast_eq_zero_iff (Residue a) (ringChar (Residue a))] at hz
  have ha := CharP.char_is_prime (Residue a) (ringChar (Residue a))
  exact h ((Nat.prime_dvd_prime_iff_eq ha hp).mp (ha.dvd_of_dvd_pow hz))

private lemma gauss_frobenius_pow {F L : Type*} [Field F] [Fintype F] [Field L]
    (p : ℕ) [Fact p.Prime] [CharP L p] (χ : MulChar F L) (ψ : AddChar F L) (n : ℕ) :
    gaussSum χ ψ ^ p ^ n = gaussSum (χ ^ p ^ n) (ψ ^ p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p, pow_mul, ih, gaussSum_frob p, ← pow_mul, ← pow_mul]

private lemma cubicNormCast {a ζ : 𝓞 K} [Fact (Prime a)] (ha : (3 : 𝓞 K) ∣ a - 1)
    (hζ : IsPrimitiveRoot ζ 3) : (absN a : 𝓞 K) = a * cubicConj a := by
  have e := cubicNorm a
  rw [(cubicJacobi ha hζ).2, Int.cast_natCast] at e
  exact e

private lemma cubicFrob {a b ζ : 𝓞 K} [Fact (Prime a)] [Fact (Prime b)]
    (ha : (3 : 𝓞 K) ∣ a - 1) (hb : (3 : 𝓞 K) ∣ b - 1) (hζ : IsPrimitiveRoot ζ 3)
    (h : ringChar (Residue a) ≠ ringChar (Residue b)) :
    cubicChar ha hζ (red a (absN b : 𝓞 K)) *
      cubicChar hb hζ (red b ((absN a : 𝓞 K) * a)) = 1 := by
  classical
  -- Form the Gauss sum in a field of the second prime’s residue characteristic.
  let ψ := AddChar.FiniteField.primitiveChar (Residue a) (Residue b) h.symm
  let L := CyclotomicField ψ.n (Residue b)
  let i : Residue b →+* L := algebraMap _ _
  let f := i.comp (red b)
  let χ := (cubicChar ha hζ).ringHomComp f
  let q := absN b
  obtain ⟨n, hp, hn⟩ := absN_eq_pow_char b
  let : Fact (Nat.Prime (ringChar (Residue b))) := ⟨hp⟩
  have hc : ringChar L = ringChar (Residue b) := (Algebra.ringChar_eq (Residue b) L).symm
  have : CharP L (ringChar (Residue b)) := ringChar.of_eq hc
  have hχ₃ : χ ^ 3 = 1 := by
    refine MulChar.ext fun x ↦ ?_
    rw [MulChar.pow_apply' _ (by decide), MulChar.one_apply_coe]
    change f (cubicChar ha hζ x) ^ 3 = 1
    rw [← map_pow, cubicChar_cube ha hζ x.ne_zero, map_one]
  have hχ : χ ≠ 1 := by
    intro e
    apply cubicChar_ne_one ha hζ
    refine MulChar.ext fun x ↦ ?_
    rw [MulChar.one_apply_coe]
    refine red_inj_cubic hb hζ (Or.inl (cubicChar_cube ha hζ x.ne_zero))
      (Or.inl (one_pow _)) ?_
    apply i.injective
    have he := congrArg (fun φ : MulChar (Residue a) L ↦ φ x) e
    simpa only [χ, f, MulChar.ringHomComp_apply, RingHom.comp_apply, MulChar.one_apply_coe,
      map_one] using he
  have ho : orderOf χ = 3 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime hχ₃ hχ
  let g := gaussSum χ ψ.char
  have hg₃ : g ^ 3 = -(absN a : L) * f a := by
    have e := gaussSum_pow_eq_prod_jacobiSum (χ := χ) (by rw [ho]; decide) ψ.prim
    rw [ho, show 3 - 1 = 2 by decide, show Ico 1 2 = {1} by decide, prod_singleton,
      pow_one, char_neg_one χ hχ₃, one_mul, card_residue] at e
    dsimp only [χ] at e
    rw [jacobiSum_ringHomComp, (cubicJacobi ha hζ).1, map_neg] at e
    simpa [g, mul_neg, neg_mul] using e
  have hg : g ≠ 0 := by
    apply gaussSum_ne_zero_of_nontrivial _ hχ ψ.prim
    simpa [card_residue, ← map_natCast i] using
      (show i (absN a : Residue b) ≠ 0 from fun e ↦
        cast_absN_ne_zero h.symm (i.injective (e.trans (map_zero _).symm)))
  have hq : (q : Residue a) ≠ 0 := cast_absN_ne_zero h
  let u := Units.mk0 (q : Residue a) hq
  have hq_exp : q = 3 * cubicExp b + 1 := by
    have := (exp_spec hb hζ).2
    have := (exp_spec hb hζ).1
    dsimp [q]
    omega
  have hχq : χ ^ q = χ := by
    rw [hq_exp, pow_succ, pow_mul, hχ₃, one_pow, one_mul]
  have hfrob : g ^ q = gaussSum χ (ψ.char.mulShift (q : Residue a)) := calc
    _ = gaussSum (χ ^ q) (ψ.char ^ q) := by
      change gaussSum χ ψ.char ^ absN b = gaussSum (χ ^ absN b) (ψ.char ^ absN b)
      rw [hn]
      exact gauss_frobenius_pow (ringChar (Residue b)) χ ψ.char (n : ℕ)
    _ = _ := by rw [hχq, AddChar.pow_mulShift]
  have hshift : χ (q : Residue a) * g ^ q = g := by
    rw [hfrob]
    exact gaussSum_mulShift χ ψ.char u
  let v := (absN a : 𝓞 K) * a
  have hgV : g ^ 3 = -f v := by
    rw [hg₃, neg_mul]
    simp only [v, map_mul, map_natCast]
  have hv : red b v ≠ 0 := by
    intro e
    apply hg
    apply (pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp
    rw [hgV]
    change -i (red b v) = 0
    rw [e, map_zero, neg_zero]
  have hneg := cubicChar_red hb hζ (-1 : Residue b)
  rw [char_neg_one _ (cubicChar_pow hb hζ), map_one] at hneg
  have hnegL : (-1 : L) ^ cubicExp b = 1 := by
    simpa only [map_one, map_pow, map_neg] using (congrArg i hneg).symm
  have hgq : g ^ q = f v ^ cubicExp b * g := by
    rw [hq_exp, pow_succ, pow_mul, hgV, neg_eq_neg_one_mul, mul_pow, hnegL, one_mul]
  have hvalue : χ (q : Residue a) * f v ^ cubicExp b = 1 := by
    apply mul_right_cancel₀ hg
    rw [one_mul, mul_assoc, ← hgq, hshift]
  apply red_inj_cubic hb hζ
  · left
    rw [mul_pow, cubicChar_cube ha hζ, cubicChar_cube hb hζ hv, mul_one]
    simpa [q] using hq
  · exact Or.inl (one_pow _)
  · apply i.injective
    rw [map_one, map_mul, map_mul, map_natCast, cubicChar_red, map_pow]
    exact hvalue

private lemma absN_eq_char_of_shared_char {a b : 𝓞 K} [Fact (Prime a)] [hb : Fact (Prime b)]
    (h : ringChar (Residue a) = ringChar (Residue b)) (hab : ¬ b ∣ a) :
    absN a = ringChar (Residue a) := by
  let p := ringChar (Residue a)
  obtain ⟨n, hp, hn⟩ := absN_eq_pow_char a
  have hpa : a ∣ (p : 𝓞 K) := (red_zero_iff ..).mp (by
    rw [map_natCast]
    exact (CharP.cast_eq_zero_iff (Residue a) p _).mpr dvd_rfl)
  have hpb : b ∣ (p : 𝓞 K) := (red_zero_iff ..).mp (by
    rw [map_natCast]
    change (ringChar (Residue a) : Residue b) = 0
    rw [h]
    exact (CharP.cast_eq_zero_iff (Residue b) (ringChar (Residue b)) _).mpr dvd_rfl)
  obtain ⟨c, hc⟩ := hpa
  have hbc : b ∣ c := hb.out.dvd_or_dvd (hc ▸ hpb) |>.resolve_left hab
  have hcast : absN (p : 𝓞 K) = p ^ 2 := by
    calc
      _ = (residueIdeal (p : 𝓞 K)).absNorm := (Ideal.absNorm_span_singleton _).symm
      _ = _ := by rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, cubicDegree]
  have he := congrArg (fun x : 𝓞 K ↦ (Algebra.norm ℤ x).natAbs) hc
  simp only [map_mul, Int.natAbs_mul] at he
  change absN (p : 𝓞 K) = absN a * absN c at he
  change absN a = p ^ (n : ℕ) at hn
  rw [hcast, hn] at he
  have hle : (n : ℕ) ≤ 2 :=
    (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ⟨_, he⟩
  have hn₁ : (n : ℕ) = 1 := by
    by_contra hne
    have e : (n : ℕ) = 2 := by have := n.pos; omega
    rw [e] at he
    have hu : absN c = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (by
      rw [← he, mul_one])
    exact hb.out.not_isUnit (isUnit_of_dvd_unit hbc (normUnit hu))
  simpa only [hn₁, pow_one] using hn

private lemma sum_pow_pos {F : Type*} [Field F] [Fintype F] (m : ℕ) (hm : m ≠ 0) :
    (∑ x : F, x ^ m) = if Fintype.card F - 1 ∣ m then -1 else 0 := by
  classical
  let f : Fˣ ↪ F := ⟨fun x ↦ x, Units.val_injective⟩
  have hf : (univ : Finset Fˣ).map f = univ \ {0} := by
    ext x
    simp only [mem_map, mem_univ, true_and, mem_sdiff, mem_singleton]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.ne_zero, fun hx ↦ ⟨Units.mk0 x hx, rfl⟩⟩
  rw [← sum_sdiff ({0} : Finset F).subset_univ, sum_singleton, zero_pow hm, add_zero,
    ← hf, sum_map]
  exact FiniteField.sum_pow_units F m

private lemma cubic_binomial_sum {F : Type*} [Field F] [Fintype F] (k : ℕ) (hk : 0 < k)
    (hc : Fintype.card F - 1 = 3 * k) :
    (∑ x : F, x ^ (2 * k) * (1 - x) ^ (2 * k)) = -((-1 : F) ^ k * ((2 * k).choose k : F)) := by
  classical
  rw [sum_pow_mul_one_sub_pow, sum_eq_single k]
  · rw [sum_pow_pos _ (by omega), hc, ite_eq_left (by
      rw [show 2 * k + k = 3 * k by omega]), mul_neg_one]
  · intro i hi hne
    have hid : ¬ 3 * k ∣ 2 * k + i := by
      rintro ⟨j, hj⟩
      have hi' := mem_range.mp hi
      have hj₁ : j = 1 := by
        by_contra hj₁
        have hj₂ : 2 ≤ j := by
          have : j ≠ 0 := by rintro rfl; simp at hj; omega
          omega
        have := Nat.mul_le_mul_left (3 * k) hj₂
        omega
      simp [hj₁] at hj
      omega
    rw [sum_pow_pos _ (by omega), hc, ite_eq_right hid, mul_zero]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

private lemma wilson_cubic_binomial {F : Type*} [Field F] (p k : ℕ) [Fact p.Prime] [CharP F p]
    (hp : p - 1 = 3 * k) :
    (((-1 : F) ^ k * ((2 * k).choose k : F)) * (k.factorial : F) ^ 3) = -1 := by
  classical
  have hp' : p = 3 * k + 1 := by
    have := (Fact.out : p.Prime).pos
    omega
  have hpz : (p : F) = 0 := (CharP.cast_eq_zero_iff F p _).mpr dvd_rfl
  have htail : (∏ j ∈ range k, ((2 * k + j + 1 : ℕ) : F)) =
      (-1 : F) ^ k * (k.factorial : F) := by
    rw [← prod_range_reflect (fun j ↦ ((2 * k + j + 1 : ℕ) : F)) k]
    calc
      _ = ∏ j ∈ range k, (-1 : F) * ((j + 1 : ℕ) : F) := by
        apply prod_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        have he : (2 * k + (k - 1 - j) + 1 : ℕ) + (j + 1) = p := by omega
        have hs := congrArg (fun z : ℕ ↦ (z : F)) he
        rw [Nat.cast_add, hpz] at hs
        rw [neg_one_mul]
        exact eq_neg_of_add_eq_zero_left hs
      _ = _ := by rw [prod_mul_distrib, prod_const, card_range,
        Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  have hfact : ((p - 1).factorial : F) =
      ((2 * k).factorial : F) * ((-1 : F) ^ k * (k.factorial : F)) := by
    rw [hp, show 3 * k = 2 * k + k by omega, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
      prod_range_add _ (2 * k) k, htail, ← Nat.cast_prod, ← Nat.factorial_eq_prod_range_add_one]
  have hw : ((p - 1).factorial : F) = -1 := by
    simpa only [map_natCast, map_neg, map_one] using
      congrArg (ZMod.castHom (dvd_refl p) F) (ZMod.wilsons_lemma (p := p))
  have hchoose := congrArg (fun z : ℕ ↦ (z : F))
    (Nat.add_choose_mul_factorial_mul_factorial k k)
  push_cast at hchoose
  rw [show k + k = 2 * k by omega] at hchoose
  rw [hfact, ← hchoose] at hw
  linear_combination hw

private lemma sharedChar_symbol {a b ζ : 𝓞 K} [Fact (Prime a)] [hbP : Fact (Prime b)]
    (ha : (3 : 𝓞 K) ∣ a - 1) (hb : (3 : 𝓞 K) ∣ b - 1) (hζ : IsPrimitiveRoot ζ 3)
    (h : ringChar (Residue a) = ringChar (Residue b)) (hab : ¬ b ∣ a) (hba : ¬ a ∣ b) :
    cubicChar hb hζ (red b a) = 1 := by
  classical
  let p := ringChar (Residue b)
  have hNa : absN a = p := (absN_eq_char_of_shared_char h hab).trans h
  have hNb : absN b = p := absN_eq_char_of_shared_char h.symm hba
  have hbc : b ∣ cubicConj a := by
    refine (hbP.out.dvd_or_dvd ?_).resolve_left hab
    rw [← cubicNormCast ha hζ, hNa]
    apply (red_zero_iff ..).mp
    rw [map_natCast]
    exact (CharP.cast_eq_zero_iff (Residue b) p _).mpr dvd_rfl
  let f : Residue a →+* Residue b :=
    Ideal.Quotient.lift (residueIdeal a) ((red b).comp (cubicConj (K := K)).toRingHom)
      (fun x hx ↦ (red_zero_iff ..).mpr (hbc.trans (map_dvd cubicConj
        (Ideal.mem_span_singleton.mp hx))))
  have hf (x : 𝓞 K) : f (red a x) = red b (cubicConj x) := rfl
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨red a (cubicConj t), by rw [hf, cubicConj_cubicConj]⟩
  let e : Residue a ≃ Residue b := Equiv.ofBijective f ⟨f.injective, hsurj⟩
  let k := cubicExp b
  have hk : 0 < k := (exp_spec hb hζ).1
  have hpk : p - 1 = 3 * k := by
    have he := (exp_spec hb hζ).2
    rw [← hNb, ← he]
  have hka : cubicExp a = k := by
    dsimp [cubicExp, k]
    rw [hNa, hNb]
  -- Reduction at the conjugate prime squares the character values.
  have hchar (x : Residue a) : red b (cubicChar ha hζ x) = (f x) ^ (2 * k) := by
    by_cases hx : x = 0
    · simp [hx, MulChar.map_zero, show 2 * k ≠ 0 by omega]
    rw [← cubicConj_cubicConj (cubicChar ha hζ x), ← hf, cubicConj_root
      (cubicChar_cube ha hζ hx), map_pow, cubicChar_red, hka, map_pow, map_pow, ← pow_mul,
      mul_comm k]
  have hsum : -(red b a) = ∑ x : Residue b, x ^ (2 * k) * (1 - x) ^ (2 * k) := by
    rw [← map_neg, ← (cubicJacobi ha hζ).1, jacobiSum, map_sum]
    apply Fintype.sum_equiv e
    intro x
    change red b (cubicChar ha hζ x * cubicChar ha hζ (1 - x)) =
      (f x) ^ (2 * k) * (1 - f x) ^ (2 * k)
    rw [map_mul, hchar, hchar, map_sub, map_one]
  have hval : red b a = (-1 : Residue b) ^ k * ((2 * k).choose k : Residue b) := by
    rw [cubic_binomial_sum k hk (by rw [card_residue, hNb, hpk])] at hsum
    exact neg_injective hsum
  have : Fact p.Prime := ⟨CharP.char_is_prime (Residue b) p⟩
  have hw := wilson_cubic_binomial (F := Residue b) p k hpk
  rw [← hval] at hw
  have hkfac : (k.factorial : Residue b) ≠ 0 := by
    intro hz
    simp [hz] at hw
  have hpow := congrArg (· ^ k) hw
  rw [mul_pow, ← pow_mul, ← hpk, ← hNb, ← card_residue,
    FiniteField.pow_card_sub_one_eq_one _ hkfac, mul_one] at hpow
  have hsign := cubicChar_red hb hζ (-1 : Residue b)
  rw [char_neg_one _ (cubicChar_pow hb hζ), map_one] at hsign
  refine red_inj_cubic hb hζ (Or.inl (cubicChar_cube hb hζ
    (fun hz ↦ hab ((red_zero_iff ..).mp hz)))) (Or.inl (one_pow _)) ?_
  rw [cubicChar_red, map_one]
  exact hpow.trans hsign.symm

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma member_cube {ζ ω : 𝓞 K} (hζ : IsPrimitiveRoot ζ 3)
    (hω : ω ∈ ({1, ζ, ζ ^ 2} : Set (𝓞 K))) : ω ^ 3 = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
  rcases hω with rfl | rfl | rfl
  · exact one_pow _
  · exact hζ.pow_eq_one
  · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

omit [IsCyclotomicExtension {3} ℚ K] in
private lemma symbol_eq {a b ζ ω : 𝓞 K} [Fact (Prime b)]
    (hb : (3 : 𝓞 K) ∣ b - 1) (hζ : IsPrimitiveRoot ζ 3) (hω : ω ^ 3 = 1)
    (h : b ∣ a ^ cubicExp b - ω) :
    cubicChar hb hζ (red b a) = ω ∧ ¬ b ∣ a := by
  have e := (red_eq_iff ..).mpr h
  rw [map_pow] at e
  have hne : red b a ≠ 0 := by
    intro hz
    rw [hz, zero_pow (exp_spec hb hζ).1.ne'] at e
    have he := congrArg (red b) hω
    rw [map_pow, ← e, zero_pow (by decide), map_one] at he
    exact zero_ne_one he
  exact ⟨red_inj_cubic hb hζ (Or.inl (cubicChar_cube hb hζ hne)) (Or.inl hω)
    ((cubicChar_red hb hζ _).trans e), fun hdiv ↦ hne ((red_zero_iff ..).mpr hdiv)⟩

end Helpers

/-- **Cubic reciprocity.** Let $K$ be the cyclotomic field generated by a primitive cube root of
unity, with ring of integers $\mathcal{O}_K$, and let $\zeta \in \mathcal{O}_K$ be a primitive cube
root of unity. Let $\lambda_1, \lambda_2 \in \mathcal{O}_K$ be primes with
$\lambda_1 \equiv \lambda_2 \equiv 1 \pmod 3$, and write $N$ for the absolute value of the norm
from $\mathcal{O}_K$ to $\mathbb{Z}$. If $\omega_1, \omega_2 \in \{1, \zeta, \zeta^2\}$ satisfy
$\lambda_1^{(N\lambda_2 - 1)/3} \equiv \omega_1 \pmod{\lambda_2}$ and
$\lambda_2^{(N\lambda_1 - 1)/3} \equiv \omega_2 \pmod{\lambda_1}$, then $\omega_1 = \omega_2$.

Here $\mathcal{O}_K = \mathbb{Z}[\zeta]$ and $N\lambda_i \equiv 1 \pmod 3$, so the exponents are
integers. In terms of cubic residue symbols the statement is
$(\lambda_1/\lambda_2)_3 = (\lambda_2/\lambda_1)_3$; when $\lambda_1 = \lambda_2$ no such
$\omega_1$ exists and the statement is empty.

Source: Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 13 (`integers-2026-A112-lem-13`), part (c). -/
public theorem cubicResidueSymbol_reciprocity (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] (ζ : 𝓞 K) (hζ : IsPrimitiveRoot ζ 3) (lam₁ lam₂ : 𝓞 K)
    (h₁ : Prime lam₁) (h₂ : Prime lam₂) (hp₁ : (3 : 𝓞 K) ∣ lam₁ - 1)
    (hp₂ : (3 : 𝓞 K) ∣ lam₂ - 1)
    (ω₁ ω₂ : 𝓞 K) (hω₁ : ω₁ ∈ ({1, ζ, ζ ^ 2} : Set (𝓞 K)))
    (hω₂ : ω₂ ∈ ({1, ζ, ζ ^ 2} : Set (𝓞 K)))
    (h₁₂ : lam₂ ∣ lam₁ ^ (((Algebra.norm ℤ lam₂).natAbs - 1) / 3) - ω₁)
    (h₂₁ : lam₁ ∣ lam₂ ^ (((Algebra.norm ℤ lam₁).natAbs - 1) / 3) - ω₂) :
    ω₁ = ω₂
    := by
  classical
  have : Fact (Prime lam₁) := ⟨h₁⟩
  have : Fact (Prime lam₂) := ⟨h₂⟩
  obtain ⟨e₁, hd₁⟩ := symbol_eq hp₂ hζ (member_cube hζ hω₁) h₁₂
  obtain ⟨e₂, hd₂⟩ := symbol_eq hp₁ hζ (member_cube hζ hω₂) h₂₁
  by_cases hc : ringChar (Residue lam₁) = ringChar (Residue lam₂)
  · rw [← e₁, ← e₂, sharedChar_symbol hp₁ hp₂ hζ hc hd₁ hd₂,
      sharedChar_symbol hp₂ hp₁ hζ hc.symm hd₂ hd₁]
  · have hA := cubicFrob hp₁ hp₂ hζ hc
    have hB := cubicFrob hp₂ hp₁ hζ (Ne.symm hc)
    have hn₁ := cubicNormCast hp₁ hζ
    have hn₂ := cubicNormCast hp₂ hζ
    rw [hn₁, hn₂] at hA hB
    simp only [map_mul, e₁, e₂] at hA hB
    -- Both Frobenius identities contain the product of all four symbols.
    linear_combination ω₂ * hA - ω₁ * hB

end

end MetaMathlibExt
