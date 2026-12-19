/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1214.lean` (google-deepmind/formal-conjectures, commit
afaca08d0e13246a8bf8768b116e12ed36763265):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import MathlibExt.FieldTheory.Galois.KummerRootAdjoin
import MathlibExt.NumberTheory.BangZsigmondy
import MathlibExt.NumberTheory.FrobeniusDensity

/-!
# Prime support of powers minus one

For each prime `q`, adjoin a primitive `q`-th root of unity and a `q`-th root of `x` to `ℚ`.
If we further adjoin a `q`-th root of `y`, the support hypothesis forces every degree-one
prime outside a finite set to split completely in this last step. Comparing the degree-one
prime sums shows that the last step was trivial. The cyclic action on the roots then makes
the vectors of prime exponents proportional modulo `q`. Choosing `q > x * y` gives
multiplicative dependence, and primitive prime divisors distinguish unequal powers.

The argument here is independent of the paper cited in the original statement.
The proof that the generator determines the automorphism in `radical_extension` adapts
the injectivity argument in `isCyclic_adjoin_root_X_pow_sub_C` from
`MathlibExt.FieldTheory.Galois.KummerRootAdjoin`.
-/

open NumberField Ideal Polynomial Filter Topology FrobeniusDensity IntermediateField
open scoped Pointwise

namespace MathlibExt.NumberTheory.ErdosProblem1214Wanted

/-! Source record `FC-ErdosProblem1214`, ported from FormalConjectures
`ErdosProblems/1214.lean` (`theorem erdos_1214`) and checked against
erdosproblems.com/1214. The `answer(True)` wrapper is elaborated to the
direct claim. Status: resolved true (site: PROVED; Corrales-Rodrigáñez
and Schoof [CoSc97]). -/

/-- Equal prime-divisor sets of `x^n - 1` and `y^n - 1` force `x = y`. -/
@[expose] public def conjecture : Prop :=
  ∀ x y : ℕ, x ≥ 1 → y ≥ 1 →
    (∀ n : ℕ, n ≥ 1 → { p : ℕ | p.Prime ∧ p ∣ x ^ n - 1 } = { p : ℕ | p.Prime ∧ p ∣ y ^ n - 1 }) →
    x = y

-- The coefficient of the logarithmic divergence is one for both number fields.
private theorem not_double (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    (S : Finset ℕ) : ∃ p, p.Prime ∧ p ∉ S ∧ degOneCount L p < 2 * degOneCount K p := by
  by_contra! h
  obtain ⟨a, ha⟩ := (degOneSum_add_log_isBigO K S).bound
  obtain ⟨b, hb⟩ := (degOneSum_add_log_isBigO L S).bound
  have ht : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (1 : ℝ))
        (tendsto_id.sub_const (1 : ℝ)) (a := 1))
    · filter_upwards [self_mem_nhdsWithin] with s hs using sub_pos.mpr hs
  have hlog := (Real.tendsto_log_nhdsGT_zero.comp ht).eventually
    (eventually_lt_atBot (-2 * a - b))
  have hgt : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, h₁, h₂, h₃⟩ := (hgt.and (ha.and (hb.and hlog))).exists
  have hle := ((summable_degOne_term K S hs).mul_left (2 : ℝ)).tsum_le_tsum
    (g := fun p : ℕ => (if p ∈ S then 0 else (degOneCount L p : ℝ)) * (p : ℝ) ^ (-s))
    (fun p => by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      split_ifs with hp
      · simp
      by_cases hprime : p.Prime
      · exact_mod_cast h p hprime hp
      · simp [degOneCount_of_not_prime K hprime, degOneCount_of_not_prime L hprime])
    (summable_degOne_term L S hs)
  rw [tsum_mul_left] at hle
  simp only [Real.norm_eq_abs, abs_one, mul_one, abs_le] at h₁ h₂
  change Real.log (s - 1) < -2 * a - b at h₃
  linarith

private theorem residue_char {K : Type*} [Field K] {p : ℕ}
    (P : Ideal (𝓞 K)) [P.LiesOver (ratPrimeIdeal p)] : CharP ((𝓞 K) ⧸ P) p := by
  constructor
  intro n
  rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
  simpa only [map_natCast, Int.cast_natCast, ratPrimeIdeal, mem_span_singleton,
    Int.natCast_dvd_natCast] using (P.mem_of_liesOver (ratPrimeIdeal p) (n : ℤ)).symm

private theorem pow_sub_one_dvd_iff {x n p : ℕ} (hx : 0 < x) (F : Type*)
    [Ring F] [CharP F p] : p ∣ x ^ n - 1 ↔ (x : F) ^ n = 1 := by
  rw [← CharP.cast_eq_zero_iff F p, Nat.cast_sub (show 1 ≤ x ^ n from Nat.one_le_pow n x hx),
    Nat.cast_pow, Nat.cast_one, sub_eq_zero]

attribute [local instance] Ideal.Quotient.field

-- A prime of norm p in the first field supplies q ∣ p - 1 and x^((p-1)/q) = 1 mod p.
private theorem residue_exponent {K : Type*} [Field K]
    {x q p : ℕ} (hx : 0 < x) (hq : 0 < q) (hpx : ¬p ∣ x) (hpq : ¬p ∣ q)
    {ζ α : K} (hζ : IsPrimitiveRoot ζ q) (hα : α ^ q = x)
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (ratPrimeIdeal p)] [Fact p.Prime]
    (hP : Nat.card ((𝓞 K) ⧸ P) = p) : ∃ n, p - 1 = q * n ∧ p ∣ x ^ n - 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  have : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := ℤ) P
    (by rw [← P.over_def (ratPrimeIdeal p)]; infer_instance)
  have := residue_char P (p := p)
  have : NeZero (q : (𝓞 K) ⧸ P) := ⟨mt (CharP.cast_eq_zero_iff _ p q).mp hpq⟩
  have := (Nat.card_pos_iff.mp (hP.symm ▸ (Fact.out : p.Prime).pos :
    0 < Nat.card ((𝓞 K) ⧸ P))).2
  let _ := Fintype.ofFinite ((𝓞 K) ⧸ P)
  rw [Nat.card_eq_fintype_card] at hP
  let f := Ideal.Quotient.mk P
  have hz : IsPrimitiveRoot (f hζ.toInteger) q := by
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic q f]
    exact (hζ.toInteger_isPrimitiveRoot.isRoot_cyclotomic hq).map f
  have hd : q ∣ p - 1 := by
    apply hz.dvd_of_pow_eq_one
    rw [← hP]
    exact FiniteField.pow_card_sub_one_eq_one _ (hz.ne_zero hq.ne')
  obtain ⟨n, hn⟩ := hd
  refine ⟨n, hn, (pow_sub_one_dvd_iff hx ((𝓞 K) ⧸ P)).mpr ?_⟩
  let a : 𝓞 K := ⟨α, IsIntegral.of_pow hq (hα.symm ▸ isIntegral_natCast x)⟩
  have ha : a ^ q = (x : 𝓞 K) := by apply RingOfIntegers.ext; exact hα
  have he : f a ^ q = x := by rw [← map_pow, ha, map_natCast]
  have hnz : f a ≠ 0 := by
    intro h
    rw [h, zero_pow hq.ne'] at he
    exact hpx ((CharP.cast_eq_zero_iff _ p x).mp he.symm)
  rw [← he, ← pow_mul, ← hn, ← hP]
  exact FiniteField.pow_card_sub_one_eq_one _ hnz

-- Two distinct roots cannot reduce to the same nonzero simple root.
private theorem eq_of_same_reduction {R F : Type*} [CommRing R] [IsDomain R]
    [CommRing F] [IsDomain F]
    (f : R →+* F) {a b : R} {q : ℕ} (hq : (q : F) ≠ 0) (hb : f b ≠ 0)
    (he : a ^ q = b ^ q) (hf : f a = f b) : a = b := by
  by_contra h
  have hz := geom_sum₂_mul a b q
  rw [he, sub_self] at hz
  have hr := congrArg f ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h))
  simp only [map_sum, map_mul, map_pow, hf, geom_sum₂_self, map_zero] at hr
  exact mul_ne_zero hq (pow_ne_zero _ hb) hr

-- In a simple radical extension, knowing that the generator reduces to the prime
-- field suffices to make the stabilizer trivial, away from the bad characteristics.
private theorem trivial_stabilizer {K L : Type*} [Field K] [Field L] [Algebra K L]
    {y q p n : ℕ} [Fact p.Prime] (hy : 0 < y) (hq : 0 < q) (hpq : ¬p ∣ q)
    (hn : p - 1 = q * n) (hd : p ∣ y ^ n - 1)
    {β : L} (hβ : β ^ q = y) (hgen : ∀ σ : Gal(L/K), σ β = β → σ = 1)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (ratPrimeIdeal p)] :
    MulAction.stabilizer Gal(L/K) Q = ⊥ := by
  have hp := (Fact.out : p.Prime)
  have : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := ℤ) Q
    (by rw [← Q.over_def (ratPrimeIdeal p)]; infer_instance)
  have := residue_char Q (p := p)
  let f := Ideal.Quotient.mk Q
  let b : 𝓞 L := ⟨β, IsIntegral.of_pow hq (hβ.symm ▸ isIntegral_natCast y)⟩
  have hb : b ^ q = (y : 𝓞 L) := by apply RingOfIntegers.ext; exact hβ
  have he : f b ^ (p - 1) = 1 := by
    rw [hn, pow_mul, ← map_pow, hb, map_natCast]
    exact (pow_sub_one_dvd_iff hy ((𝓞 L) ⧸ Q)).mp hd
  have hb0 : f b ≠ 0 := by
    intro h
    rw [h, zero_pow (by have := hp.two_le; omega : p - 1 ≠ 0)] at he
    exact zero_ne_one he
  have hprim : f b ^ p = f b := by rw [← pow_sub_one_mul hp.ne_zero, he, one_mul]
  obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p _).mp
    ((Subfield.mem_bot_iff_pow_eq_self _ p).mpr hprim)
  have hm' : b - (m : 𝓞 L) ∈ Q := Ideal.Quotient.eq.mp (by rw [map_intCast]; exact hm.symm)
  refine (Subgroup.eq_bot_iff_forall _).mpr fun σ hσ => hgen σ ?_
  have hs := Ideal.smul_mem_pointwise_smul σ _ Q hm'
  have hi : σ • (m : 𝓞 L) = (m : 𝓞 L) := by
    apply RingOfIntegers.ext
    change σ (m : L) = m
    exact map_intCast σ m
  rw [MulAction.mem_stabilizer_iff.mp hσ, smul_sub, hi] at hs
  have heq : f (σ • b) = f b := (Ideal.Quotient.eq.mpr hs).trans (by rw [map_intCast]; exact hm)
  have heq' : (σ • b) ^ q = b ^ q := by
    apply RingOfIntegers.ext
    change σ β ^ q = β ^ q
    rw [← map_pow, hβ, map_natCast]
  exact congrArg (fun z : 𝓞 L => (z : L)) (eq_of_same_reduction f
    (mt (CharP.cast_eq_zero_iff _ p q).mp hpq) hb0 heq' heq)

-- Each degree-one prime downstairs has a disjoint fiber of at least two
-- degree-one primes upstairs if the extension is nontrivial and each stabilizer is trivial.
private theorem double_count {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (hdeg : 2 ≤ Nat.card Gal(L/K))
    {p : ℕ} (hp : p.Prime)
    (hs : ∀ P ∈ (ratPrimeIdeal p).primesOver (𝓞 K), Nat.card ((𝓞 K) ⧸ P) = p →
      ∀ Q ∈ P.primesOver (𝓞 L), MulAction.stabilizer Gal(L/K) Q = ⊥) :
    2 * degOneCount K p ≤ degOneCount L p := by
  classical
  rw [degOneCount_of_prime K hp, degOneCount_of_prime L hp]
  let S := {P ∈ (ratPrimeIdeal p).primesOver (𝓞 K) | Nat.card ((𝓞 K) ⧸ P) = p}
  let T := {Q ∈ (ratPrimeIdeal p).primesOver (𝓞 L) | Nat.card ((𝓞 L) ⧸ Q) = p}
  have hS : S.Finite := (Algebra.QuasiFinite.finite_primesOver _).subset (fun _ h => h.1)
  have hT : T.Finite := (Algebra.QuasiFinite.finite_primesOver _).subset (fun _ h => h.1)
  have he (P : Ideal (𝓞 K)) (hP : P ∈ S) :
      P.ramificationIdxIn (𝓞 L) * P.inertiaDegIn (𝓞 L) = 1 := by
    have := hP.1.1
    obtain ⟨⟨Q, hQ, ho⟩⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 L)))
    rw [← Ideal.card_stabilizer_eq (G := Gal(L/K)) P Q,
      hs P hP.1 hP.2 Q ⟨hQ, ho⟩, Subgroup.card_bot]
  have hsub : (⋃ P ∈ S, P.primesOver (𝓞 L)) ⊆ T := by
    intro Q hQ
    obtain ⟨P, hP, hq, ho⟩ := Set.mem_iUnion₂.mp hQ
    have := hP.1.1
    have := hP.1.2
    refine ⟨⟨hq, Ideal.LiesOver.trans Q P _⟩, ?_⟩
    have hf : Q.inertiaDeg (𝓞 K) = 1 := by
      rw [← Ideal.inertiaDegIn_eq_inertiaDeg P Q Gal(L/K)]
      apply Nat.eq_one_of_dvd_one
      rw [← he P hP]
      exact dvd_mul_left _ _
    rw [← Ideal.absNorm_eq_natCard, ← Ideal.absNorm_pow_inertiaDeg P Q, hf, pow_one,
      Ideal.absNorm_eq_natCard, hP.2]
  have hdis : S.PairwiseDisjoint (fun P => P.primesOver (𝓞 L)) := by
    intro P _ P' _ hne
    refine Set.disjoint_left.mpr fun Q h₁ h₂ => hne ?_
    have := h₁.2
    have := h₂.2
    exact (Q.over_def P).trans (Q.over_def P').symm
  refine le_trans ?_ (Set.ncard_le_ncard hsub hT)
  rw [hS.ncard_biUnion (fun P _ => Algebra.QuasiFinite.finite_primesOver P) hdis,
    finsum_mem_eq_finite_toFinset_sum _ hS, Set.ncard_eq_toFinset_card S hS, mul_comm,
    ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun P hP => ?_
  have hmem := hS.mem_toFinset.mp hP
  have := hmem.1.1
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 L) Gal(L/K)
  rw [he P hmem, mul_one] at h
  exact hdeg.trans_eq h.symm

-- A simple radical extension comes with a generator on which its automorphisms
-- can be tested. We use this twice, first for y over K, then for x over ℚ(ζ).
private theorem radical_extension {F : Type} [Field F] [NumberField F] {q : ℕ}
    {ζ : F} (hq : 0 < q) (hζ : IsPrimitiveRoot ζ q) {x : ℕ} (hx : 0 < x) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (_ : IsGalois F K)
      (_ : IsCyclic Gal(K/F)) (α : K), α ^ q = (x : K) ∧
        ∀ σ : Gal(K/F), σ α = α → σ = 1 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x : AlgebraicClosure F) hq
  have hx0 : (x : F) ≠ 0 := by exact_mod_cast hx.ne'
  obtain ⟨_, _, _, hg, hc, _⟩ := isCyclic_adjoin_root_X_pow_sub_C hq hζ hx0
    (show a ^ q = algebraMap F _ (x : F) by rw [map_natCast]; exact ha)
  let K := F⟮a⟯
  refine ⟨K, inferInstance, NumberField.of_module_finite F K, inferInstance, hg, hc,
    AdjoinSimple.gen F a, ?_, ?_⟩
  · apply (algebraMap K (AlgebraicClosure F)).injective
    rw [map_pow, AdjoinSimple.algebraMap_gen, ha, map_natCast]
  · intro σ hσ
    have he : (σ : K →ₐ[F] K) = AlgHom.id F K := by
      apply adjoin_algHom_ext F
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      exact hσ
    exact AlgEquiv.ext fun z => DFunLike.congr_fun he z

private theorem transfer_root {K : Type} [Field K] [NumberField K] {x y q : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hq : 0 < q)
    (hs : ∀ n : ℕ, 0 < n → ∀ p : ℕ, p.Prime → p ∣ x ^ n - 1 → p ∣ y ^ n - 1)
    {ζ α : K} (hζ : IsPrimitiveRoot ζ q) (hα : α ^ q = x) : ∃ b : K, b ^ q = y := by
  obtain ⟨L, _, _, _, _, _, β, hβ, hgen⟩ := radical_extension hq hζ hy
  obtain ⟨p, hp, hout, hlt⟩ := not_double K L (Finset.range (x + q + 1))
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.mem_range] at hout
  have hpx : ¬p ∣ x := Nat.not_dvd_of_pos_of_lt hx (by omega)
  have hpq : ¬p ∣ q := Nat.not_dvd_of_pos_of_lt hq (by omega)
  have hsmall : Nat.card Gal(L/K) < 2 := by
    by_contra! hdeg
    refine hlt.not_ge (double_count hdeg hp ?_)
    rintro P ⟨hP, ho⟩ hcard Q ⟨hQ, ho'⟩
    obtain ⟨n, hn, hd⟩ := residue_exponent hx hq hpx hpq hζ hα P hcard
    have hn0 : 0 < n := by
      by_contra! hn0
      rw [Nat.eq_zero_of_le_zero hn0, mul_zero] at hn
      have := hp.two_le
      omega
    have : Q.LiesOver (ratPrimeIdeal p) := Ideal.LiesOver.trans Q P _
    exact trivial_stabilizer hy hq hpq hn (hs n hn0 p hp hd) hβ hgen Q
  have hpos : 0 < Nat.card Gal(L/K) := Nat.card_pos
  have := (Nat.card_eq_one_iff_unique.mp (show Nat.card Gal(L/K) = 1 by omega)).1
  obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) β).mpr
    (fun σ => by rw [Subsingleton.elim σ 1]; rfl)
  refine ⟨b, (algebraMap K L).injective ?_⟩
  rw [map_pow, hb, hβ, map_natCast]

-- A generator σ acts by multiplication by q-th roots of unity. If it moves α,
-- then σ(α)/α is primitive, so some β/α^i is fixed. If not, σ is the identity.
private theorem radical_relation {F K : Type*} [Field F] [Field K] [CharZero K]
    [Algebra F K] [FiniteDimensional F K] [IsGalois F K] [IsCyclic Gal(K/F)]
    {x y q : ℕ} (hx : 0 < x) (hy : 0 < y) (hq : q.Prime)
    {α β : K} (hα : α ^ q = x) (hβ : β ^ q = y)
    (hgen : ∀ σ : Gal(K/F), σ α = α → σ = 1) :
    ∃ (i : ℕ) (c : F), c ^ q * (x : F) ^ i = y := by
  have : Fact q.Prime := ⟨hq⟩
  have hα0 : α ≠ 0 := fun h => by
    rw [h, zero_pow hq.ne_zero] at hα
    exact hx.ne' (by exact_mod_cast hα.symm)
  have hβ0 : β ≠ 0 := fun h => by
    rw [h, zero_pow hq.ne_zero] at hβ
    exact hy.ne' (by exact_mod_cast hβ.symm)
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(K/F))
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (σ α / α) ^ i = σ β / β := by
    by_cases hs : σ α = α
    · rw [hgen σ hs]
      exact ⟨0, by rw [pow_zero]; exact (div_self hβ0).symm⟩
    have ha : (σ α / α) ^ q = 1 := by
      rw [div_pow, ← map_pow, hα, map_natCast, div_self (by exact_mod_cast hx.ne')]
    have hb : (σ β / β) ^ q = 1 := by
      rw [div_pow, ← map_pow, hβ, map_natCast, div_self (by exact_mod_cast hy.ne')]
    have hr : IsPrimitiveRoot (σ α / α) q := by
      rw [← orderOf_eq_prime ha (mt (div_eq_one_iff_eq hα0).mp hs)]
      exact IsPrimitiveRoot.orderOf _
    obtain ⟨i, _, hi⟩ := hr.eq_pow_of_pow_eq_one hb
    exact ⟨i, hi⟩
  have hfix : σ (β / α ^ i) = β / α ^ i := by
    rw [map_div₀, map_pow]
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ hα0) hβ0] at hi
    rw [div_eq_div_iff (pow_ne_zero _ ((map_ne_zero σ).mpr hα0)) (pow_ne_zero _ hα0)]
    linear_combination -hi
  obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) (β / α ^ i)).mpr (by
    intro τ
    obtain ⟨j, rfl⟩ := hσ τ
    exact MulAction.mem_fixedBy_zpow (g := σ) (a := β / α ^ i) hfix j)
  refine ⟨i, c, (algebraMap F K).injective ?_⟩
  rw [map_mul, map_pow, hc, div_pow, hβ, pow_right_comm, hα, map_pow, map_natCast,
    map_natCast, div_mul_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast hx.ne'))]

-- Taking norms down from ℚ(ζ) multiplies both exponent vectors by q - 1,
-- which cancels modulo q.
private theorem proportional_mod_prime {x y q : ℕ} (hx : 0 < x) (hy : 0 < y) (hq : q.Prime)
    (hs : ∀ n : ℕ, 0 < n → ∀ p : ℕ, p.Prime → p ∣ x ^ n - 1 → p ∣ y ^ n - 1) :
    ∃ i : ℕ, ∀ r : ℕ, i * x.factorization r ≡ y.factorization r [MOD q] := by
  have : Fact q.Prime := ⟨hq⟩
  let F := CyclotomicField q ℚ
  have : IsCyclotomicExtension {q} ℚ F := CyclotomicField.isCyclotomicExtension q ℚ
  have hz := IsCyclotomicExtension.zeta_spec q ℚ F
  obtain ⟨K, _, _, _, _, _, α, hα, hgen⟩ := radical_extension hq.pos hz hx
  obtain ⟨β, hβ⟩ := transfer_root hx hy hq.pos hs
    (hz.map_of_injective (algebraMap F K).injective) hα
  obtain ⟨i, c, hc⟩ := radical_relation hx hy hq hα hβ hgen
  have hn := congrArg (Algebra.norm ℚ) hc
  rw [map_mul, map_pow, map_pow, Algebra.norm_natCast, Algebra.norm_natCast,
    IsCyclotomicExtension.Rat.finrank q F, Nat.totient_prime hq] at hn
  have hy0 : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  have hne := mul_ne_zero_iff.mp (ne_of_eq_of_ne hn (pow_ne_zero (q - 1) hy0))
  refine ⟨i, fun r => ?_⟩
  by_cases hr : r.Prime
  · have : Fact r.Prime := ⟨hr⟩
    have hv := congrArg (padicValRat r) hn
    rw [padicValRat.mul hne.1 hne.2, padicValRat.pow, padicValRat.pow, padicValRat.pow,
      padicValRat.pow, padicValRat.of_nat, padicValRat.of_nat] at hv
    have hcop : q.Coprime (q - 1) := (Nat.coprime_self_sub_right hq.pos).mpr
      (Nat.coprime_one_right q)
    refine Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one ?_
    rw [Nat.modEq_iff_dvd, Nat.factorization_def _ hr, Nat.factorization_def _ hr]
    refine ⟨padicValRat r (Algebra.norm ℚ c), ?_⟩
    simp only [Nat.cast_mul]
    linear_combination -hv
  · rw [Nat.factorization_eq_zero_of_not_prime _ hr,
      Nat.factorization_eq_zero_of_not_prime _ hr, mul_zero]

-- At an exponent ≥ 7 there are no exceptions to Bang–Zsigmondy. Thus the
-- support at a power cannot already have occurred at any smaller positive exponent.
private theorem exponent_le {x y a b : ℕ} (hx : 1 < x) (ha : 0 < a) (hb : 0 < b)
    (he : x ^ a = y ^ b)
    (hs : ∀ n : ℕ, 0 < n → ∀ p : ℕ, p.Prime → p ∣ y ^ n - 1 → p ∣ x ^ n - 1) : a ≤ b := by
  obtain ⟨p, hp⟩ := MetaMathlibExt.bangZsigmondy_exists_primitivePrimeDivisor
    (n := a * 7) Nat.zero_lt_one hx (Nat.coprime_one_right x) (by omega)
    (by unfold MetaMathlibExt.IsBangZsigmondyExceptional; omega)
  have hdvd (m : ℕ) : (p : ℤ) ∣ (x : ℤ) ^ m - (1 : ℕ) ^ m ↔ p ∣ x ^ m - 1 := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub (Nat.one_le_pow m x (by omega))]
    simp
  have hd := (hdvd _).mp hp.dvd
  rw [pow_mul, he, ← pow_mul] at hd
  by_contra! h
  exact hp.not_dvd_of_lt (show 0 < b * 7 by omega) (by omega)
    ((hdvd _).mpr (hs _ (by omega) p hp.prime hd))

-- A single q > x*y is larger than all cross products of prime exponents.
-- Proportionality modulo q therefore gives equality of the corresponding powers.
private theorem le_of_support {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hs : ∀ n : ℕ, 0 < n → ∀ p : ℕ, p.Prime → (p ∣ x ^ n - 1 ↔ p ∣ y ^ n - 1)) : y ≤ x := by
  by_contra! hxy
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
  have hb := (hr.dvd_iff_one_le_factorization hy.ne').mp hd
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (x * y + 1)
  obtain ⟨i, hi⟩ := proportional_mod_prime hx hy hprime (fun n hn p hp => (hs n hn p hp).mp)
  have hyq : y < q := by nlinarith
  have ha : 0 < x.factorization r := by
    have hrq := hi r
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hrq
    have := hrq.eq_of_lt_of_lt hprime.pos ((Nat.factorization_lt r hy.ne').trans hyq)
    omega
  have hx1 : 1 < x := lt_of_le_of_lt ha (Nat.factorization_lt r hx.ne')
  have he : x ^ y.factorization r = y ^ x.factorization r := by
    refine Nat.factorization_inj (pow_ne_zero _ hx.ne') (pow_ne_zero _ hy.ne') ?_
    ext s
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hm : y.factorization r * x.factorization s ≡
        x.factorization r * y.factorization s [MOD q] := by
      refine ((hi r).symm.mul_right _).trans ?_
      rw [mul_assoc, mul_left_comm]
      exact (hi s).mul_left _
    apply hm.eq_of_lt_of_lt
    · have ht := Nat.mul_le_mul (Nat.factorization_lt r hy.ne').le
        (Nat.factorization_lt s hx.ne').le
      rw [mul_comm y x] at ht
      omega
    · have ht := Nat.mul_le_mul (Nat.factorization_lt r hx.ne').le
        (Nat.factorization_lt s hy.ne').le
      omega
  have hle := exponent_le hx1 hb ha he (fun n hn p hp => (hs n hn p hp).mpr)
  exact (Nat.pow_lt_pow_left hxy ha.ne').not_ge
    (he.symm.trans_le (Nat.pow_le_pow_right hx hle))

/--
Resolved true: Peer-reviewed paper answers exactly this question. Lean edge cases check out: x =
1 makes every prime divide x^n - 1 = 0, which forces y = 1; for x, y >= 2 Theorem 1 both ways
gives x = y. Single target, holds. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: C. Corrales-Rodrigáñez and R. Schoof, The
support problem and its elliptic analogue, J. Number Theory 64 (1997), 276-290,
https://blogs.mat.ucm.es/ccorrale/wp-content/uploads/sites/60/2021/05/support.pdf; Erdős
Problems #1214, https://www.erdosproblems.com/1214. Moved from
`OpenConjectures/NumberTheory/ErdosProblem1214`.
-/
public theorem conjecture_holds : conjecture := by
  intro x y hx hy h
  have hs (n : ℕ) (hn : 0 < n) (p : ℕ) (hp : p.Prime) : p ∣ x ^ n - 1 ↔ p ∣ y ^ n - 1 := by
    simpa only [Set.mem_ofPred_eq, hp, true_and] using Set.ext_iff.mp (h n hn) p
  exact le_antisymm (le_of_support hy hx (fun n hn p hp => (hs n hn p hp).symm))
    (le_of_support hx hy hs)

end MathlibExt.NumberTheory.ErdosProblem1214Wanted
