/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LocallyNilpotentPolynomials
import MathlibExt.NumberTheory.BangZsigmondy
import MathlibExt.NumberTheory.FrobeniusDensity
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Primes avoiding an exponential sequence

`MetaMathlibExt.infinite_primes_not_dvd_mul_pow_sub` gives infinitely many primes avoiding every
term of `γ * α ^ n - β` when the nonzero ratio `β / γ` is outside the integer powers of `α`.

The degree-one prime asymptotic forces the prime valuations of the two numbers to be
proportional. Prescribing the order of the base modulo auxiliary primes then determines
the exponent and sign.

Source: Sayak Sengupta, *Locally Nilpotent Polynomials over Z*, INTEGERS 24 (2024),
Article A13, Lemma 3.2.
-/

namespace MetaMathlibExt

open Polynomial NumberField Filter Topology Asymptotics

private theorem no_degreeOne_growth (K L : Type*) [Field K] [Field L]
    [NumberField K] [NumberField L] (S : Finset ℕ)
    (h : ∀ p ∉ S, 2 * FrobeniusDensity.degOneCount K p ≤ FrobeniusDensity.degOneCount L p) :
    False := by
  let f (c : ℕ → ℕ) (s : ℝ) :=
    ∑' p : ℕ, (if p ∈ S then 0 else (c p : ℝ)) * (p : ℝ) ^ (-s)
  let c₁ := FrobeniusDensity.degOneCount K
  let c₂ := FrobeniusDensity.degOneCount L
  have hK : (fun s => f c₁ s + Real.log (s - 1)) =O[𝓝[>] 1] fun _ => (1 : ℝ) :=
    FrobeniusDensity.degOneSum_add_log_isBigO K S
  have hL : (fun s => f c₂ s + Real.log (s - 1)) =O[𝓝[>] 1] fun _ => (1 : ℝ) :=
    FrobeniusDensity.degOneSum_add_log_isBigO L S
  obtain ⟨cK, hcK⟩ := isBigO_iff.1 hK
  obtain ⟨cL, hcL⟩ := isBigO_iff.1 hL
  have hle : ∀ᶠ s : ℝ in 𝓝[>] 1, 2 * f c₁ s ≤ f c₂ s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 1 < s at hs
    have hsum := (FrobeniusDensity.summable_degOne_term K S hs).mul_left (2 : ℝ)
    dsimp only [f]
    rw [← tsum_mul_left]
    refine hsum.tsum_le_tsum (fun p => ?_) (FrobeniusDensity.summable_degOne_term L S hs)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    split_ifs with hp
    · simp
    exact_mod_cast h p hp
  have hsub : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun s : ℝ => s - 1) := continuous_id.sub continuous_const
      have h := hc.continuousAt (x := (1 : ℝ))
      have he := h.continuousWithinAt (s := Set.Ioi 1)
      change Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 ((1 : ℝ) - 1)) at he
      simpa only [sub_self] using he
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr hs
  have hlog := Real.tendsto_log_nhdsGT_zero.comp hsub
  have hfalse : ∀ᶠ s : ℝ in 𝓝[>] 1, False := by
    filter_upwards [hcK, hcL, hle, (tendsto_atBot.1 hlog) (-(2 * cK + cL) - 1)]
      with s hsK hsL hsl hlg
    simp only [Real.norm_eq_abs, abs_one, mul_one] at hsK hsL
    change Real.log (s - 1) ≤ _ at hlg
    have hlow := (abs_le.mp hsK).1
    have hupp := (abs_le.mp hsL).2
    linarith only [hlow, hupp, hsl, hlg]
  exact (inferInstance : (𝓝[>] (1 : ℝ)).NeBot).ne (eventually_false_iff_eq_bot.mp hfalse)

private theorem exists_prime_order_natCast {a m : ℕ} (ha : 1 < a) (hm : 6 < m) :
    ∃ p : ℕ, p.Prime ∧ orderOf (a : ZMod p) = m ∧ m < p := by
  have hexc : ¬ IsBangZsigmondyExceptional a 1 m := by
    rintro (⟨_, _, h⟩ | ⟨h, _⟩) <;> omega
  obtain ⟨p, hp⟩ := bangZsigmondy_exists_primitivePrimeDivisor one_pos ha
    (Nat.coprime_one_right a) (by omega) hexc
  let instLocalAuto1 : Fact p.Prime := ⟨hp.prime⟩
  have hcast (i : ℕ) : (a : ZMod p) ^ i = 1 ↔ (p : ℤ) ∣ (a : ℤ) ^ i - (1 : ℤ) ^ i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [sub_eq_zero]
  have hpow := (hcast m).2 hp.dvd
  have hz : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  have hord : orderOf (a : ZMod p) = m := by
    have hpos := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, by omega, hpow⟩)
    have hle := orderOf_le_of_pow_eq_one (by omega : 0 < m) hpow
    by_contra hne
    exact hp.not_dvd_of_lt hpos (lt_of_le_of_ne hle hne)
      ((hcast _).1 (pow_orderOf_eq_one _))
  have hdvd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
  rw [hord] at hdvd
  have := Nat.le_of_dvd (by have := hp.prime.two_le; omega : 0 < p - 1) hdvd
  exact ⟨p, hp.prime, hord, by omega⟩

open Ideal in
open scoped Pointwise in
private theorem split_of_residue_power {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    {l p : ℕ} [NeZero l] (hp : p.Prime) (hpl : p.Coprime l)
    {P : Ideal (𝓞 K)} [P.IsPrime] [P.LiesOver (FrobeniusDensity.ratPrimeIdeal p)]
    (hP : Nat.card (𝓞 K ⧸ P) = p) {b : ℤ}
    {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ l) {t : 𝓞 L}
    (ht : t ^ l = b) (hb : ¬ (p : ℤ) ∣ b)
    (hgen : ∀ σ : Gal(L/K), σ (t : L) = t → σ = 1)
    (u : 𝓞 K) (hu : u ^ l - (b : 𝓞 K) ∈ P) :
    (P.primesOver (𝓞 L)).ncard = Nat.card Gal(L/K) ∧
      ∀ Q : P.primesOver (𝓞 L), Nat.card (𝓞 L ⧸ Q.1) = p := by
  let instLocalAuto2 : Fact p.Prime := ⟨hp⟩
  have hPbot : P ≠ ⊥ :=
    ne_bot_of_liesOver_of_ne_bot (p := FrobeniusDensity.ratPrimeIdeal p)
      (by simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero) P
  let instLocalAuto3 : P.IsMaximal := IsPrime.isMaximal inferInstance (by simpa using hPbot)
  have hsplit (Q : P.primesOver (𝓞 L)) :
      Q.1.inertiaDeg (𝓞 K) = 1 ∧ Nat.card (Q.1.inertia Gal(L/K)) = 1 := by
    let J := Q.1
    let instLocalAuto4 : J.IsPrime := Q.2.1
    let instLocalAuto5 : J.LiesOver P := Q.2.2
    let instLocalAuto6 : J.LiesOver (FrobeniusDensity.ratPrimeIdeal p) := LiesOver.trans J P _
    let instLocalAuto7 : J.IsMaximal := IsPrime.isMaximal inferInstance
      (by simpa using ne_bot_of_liesOver_of_ne_bot hPbot J)
    let instLocalAuto8 : Field (𝓞 L ⧸ J) := Ideal.Quotient.field J
    let π := Ideal.Quotient.mk J
    let f := algebraMap (𝓞 K) (𝓞 L)
    have hcard : Nat.card (𝓞 L ⧸ J) = p ^ J.inertiaDeg (𝓞 K) := by
      have he := (Ideal.cardQuot_pow_inertiaDeg P J).symm
      change Nat.card (𝓞 L ⧸ J) = Nat.card (𝓞 K ⧸ P) ^ J.inertiaDeg (𝓞 K) at he
      rwa [hP] at he
    have hz : IsPrimitiveRoot (f ζ) l :=
      hζ.map_of_injective (FaithfulSMul.algebraMap_injective _ _)
    have hzbar : IsPrimitiveRoot (π (f ζ)) l := by
      have hJtop : J ≠ ⊤ := IsMaximal.ne_top (inferInstance : J.IsMaximal)
      refine hz.idealQuotient_mk (absNorm_eq_one_iff.not.mpr hJtop) ?_
      rw [Ideal.absNorm_apply]
      change (Nat.card (𝓞 L ⧸ J)).Coprime l
      rw [hcard]
      exact hpl.pow_left _
    have hbbar : π (b : 𝓞 L) ≠ 0 := by
      intro h
      apply hb
      have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h
      have hcomap : b ∈ J.under ℤ := by simpa using hmem
      rw [← J.over_def (FrobeniusDensity.ratPrimeIdeal p)] at hcomap
      exact Ideal.mem_span_singleton.mp hcomap
    have htbar : (π t) ^ l = π (b : 𝓞 L) := by rw [← map_pow, ht]
    have htbar0 := fun he : π t = 0 => hbbar (by simp [he, NeZero.ne l] at htbar; exact htbar.symm)
    have hubar : (π (f u)) ^ l = π (b : 𝓞 L) := by
      have hmem : f (u ^ l - (b : 𝓞 K)) ∈ J := by
        change u ^ l - (b : 𝓞 K) ∈ J.under (𝓞 K)
        rwa [← J.over_def P]
      have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      simpa only [π, map_sub, map_pow, map_intCast, sub_eq_zero] using hzero
    have hu0 : π (f u) ≠ 0 := fun he => hbbar (by simpa [he, NeZero.ne l] using hubar.symm)
    have hratio : (π t / π (f u)) ^ l = 1 := by
      rw [div_pow, htbar, hubar, div_self hbbar]
    obtain ⟨i, -, hi⟩ := hzbar.eq_pow_of_pow_eq_one hratio
    let v := ζ ^ i * u
    have hv : π t = π (f v) := by
      simpa [v, map_mul, map_pow] using (div_eq_iff hu0).mp hi.symm
    have htriv (σ : MulAction.stabilizer Gal(L/K) J) : σ.1 = 1 := by
      have hmem : t - f v ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
        simpa only [map_sub, sub_eq_zero] using hv)
      have hσmem := J.smul_mem_pointwise_smul σ.1 (t - f v) hmem
      rw [MulAction.mem_stabilizer_iff.mp σ.2] at hσmem
      have hσv : σ.1 • f v = f v := smul_algebraMap _ _
      have heq : π (σ.1 • t) = π t := by
        have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hσmem
        rw [smul_sub, hσv, map_sub, sub_eq_zero, ← hv] at hzero
        exact hzero
      have hgpow : (σ.1 • t : 𝓞 L) ^ l = b := by
        let fσ := MulSemiringAction.toRingHom Gal(L/K) (𝓞 L) σ.1
        change (fσ t) ^ l = b
        rw [← map_pow, ht, map_intCast]
      have ht0 : (t : L) ≠ 0 := by
        intro h
        have he : t = 0 := RingOfIntegers.coe_injective (by simpa using h)
        exact htbar0 (by simp [he])
      have hr : (((σ.1 • t : 𝓞 L) : L) / (t : L)) ^ l = 1 := by
        rw [div_pow]
        have h1 := congrArg (algebraMap (𝓞 L) L) hgpow
        have h2 := congrArg (algebraMap (𝓞 L) L) ht
        simp only [map_pow] at h1 h2
        change (((σ.1 • t : 𝓞 L) : L) ^ l) / (t : L) ^ l = 1
        rw [h1, ← h2, div_self (pow_ne_zero _ ht0)]
      obtain ⟨j, hj, hrel⟩ :=
        (hz.map_of_injective RingOfIntegers.coe_injective).eq_pow_of_pow_eq_one hr
      have hmul : σ.1 • t = (f ζ) ^ j * t := by
        apply RingOfIntegers.coe_injective
        push_cast
        exact (div_eq_iff ht0).mp hrel.symm
      rw [hmul, map_mul, map_pow] at heq
      have heq1 : π (f ζ) ^ j = 1 := by
        apply mul_right_cancel₀ htbar0
        simpa only [one_mul] using heq
      have hj0 := Nat.eq_zero_of_dvd_of_lt ((hzbar.pow_eq_one_iff_dvd j).mp heq1) hj
      apply hgen σ.1
      have he : σ.1 • t = t := by simpa only [hj0, pow_zero, one_mul] using hmul
      exact congrArg (algebraMap (𝓞 L) L) he
    have hst : Nat.card (MulAction.stabilizer Gal(L/K) J) = 1 := by
      refine Nat.card_eq_one_iff_exists.mpr ⟨1, fun σ => ?_⟩
      exact Subtype.ext (htriv σ)
    rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank P J] at hst
    have hf : J.inertiaDeg (𝓞 K) ∣ 1 := by
      rw [← hst]
      exact dvd_mul_left _ _
    have hi : Nat.card (J.inertia Gal(L/K)) ∣ 1 := by
      rw [← hst]
      exact dvd_mul_right _ _
    exact ⟨Nat.dvd_one.mp hf, Nat.dvd_one.mp hi⟩
  constructor
  · obtain ⟨Q⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 L)))
    let instLocalAuto9 : Q.1.IsPrime := Q.2.1
    let instLocalAuto10 : Q.1.LiesOver P := Q.2.2
    simpa only [(hsplit Q).1, (hsplit Q).2, mul_one] using
      (Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(L/K)) P Q.1)
  · intro Q
    let instLocalAuto11 : Q.1.IsPrime := Q.2.1
    let instLocalAuto12 : Q.1.LiesOver P := Q.2.2
    let instLocalAuto13 : Q.1.IsMaximal := IsPrime.isMaximal inferInstance
      (by simpa using ne_bot_of_liesOver_of_ne_bot hPbot Q.1)
    have he := (Ideal.cardQuot_pow_inertiaDeg P Q.1).symm
    change Nat.card (𝓞 L ⧸ Q.1) = Nat.card (𝓞 K ⧸ P) ^ Q.1.inertiaDeg (𝓞 K) at he
    simpa only [hP, (hsplit Q).1, pow_one] using he

open Ideal in
private theorem degOneCount_le_of_split {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] {p : ℕ} (hp : p.Prime)
    (h : ∀ P : Ideal (𝓞 K), P ∈ (FrobeniusDensity.ratPrimeIdeal p).primesOver (𝓞 K) →
      Nat.card (𝓞 K ⧸ P) = p →
        2 ≤ (P.primesOver (𝓞 L)).ncard ∧
          ∀ Q : P.primesOver (𝓞 L), Nat.card (𝓞 L ⧸ Q.1) = p) :
    2 * FrobeniusDensity.degOneCount K p ≤ FrobeniusDensity.degOneCount L p := by
  classical
  rw [FrobeniusDensity.degOneCount_of_prime K hp, FrobeniusDensity.degOneCount_of_prime L hp]
  let I := FrobeniusDensity.ratPrimeIdeal p
  let SK := {P ∈ I.primesOver (𝓞 K) | Nat.card (𝓞 K ⧸ P) = p}
  let SL := {Q ∈ I.primesOver (𝓞 L) | Nat.card (𝓞 L ⧸ Q) = p}
  let instLocalAuto14 : Fintype SK := ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) I).subset
    (show SK ⊆ I.primesOver (𝓞 K) from fun _ hP => hP.1)).fintype
  let instLocalAuto15 : Fintype SL := ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) I).subset
    (show SL ⊆ I.primesOver (𝓞 L) from fun _ hQ => hQ.1)).fintype
  let instLocalAuto16 : ∀ P : SK, Fintype (P.1.primesOver (𝓞 L)) :=
    fun P => (Algebra.QuasiFinite.finite_primesOver P.1).fintype
  let f : (Σ P : SK, P.1.primesOver (𝓞 L)) → SL := fun ⟨P, Q⟩ => ⟨Q.1, by
    let instLocalAuto17 : P.1.LiesOver I := P.2.1.2
    let instLocalAuto18 : Q.1.LiesOver P.1 := Q.2.2
    exact ⟨⟨Q.2.1, LiesOver.trans Q.1 P.1 I⟩, (h P.1 P.2.1 P.2.2).2 Q⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨P, Q⟩ ⟨P', Q'⟩ he
    have hQ : Q.1 = Q'.1 := congrArg Subtype.val he
    let instLocalAuto19 : Q.1.LiesOver P.1 := Q.2.2
    let instLocalAuto20 : Q'.1.LiesOver P'.1 := Q'.2.2
    have hP : P = P' := Subtype.ext ((Q.1.over_def P.1).trans
      ((congrArg (Ideal.under (𝓞 K)) hQ).trans (Q'.1.over_def P'.1).symm))
    subst P'
    cases (Subtype.ext hQ : Q = Q')
    rfl
  change 2 * SK.ncard ≤ SL.ncard
  rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
  calc
    2 * Fintype.card SK = ∑ _ : SK, 2 := by simp [mul_comm]
    _ ≤ ∑ P : SK, Fintype.card (P.1.primesOver (𝓞 L)) := by
      refine Finset.sum_le_sum fun P _ => ?_
      rw [Set.fintypeCard_eq_ncard]
      exact (h P.1 P.2.1 P.2.2).1
    _ = Fintype.card (Σ P : SK, P.1.primesOver (𝓞 L)) := Fintype.card_sigma.symm
    _ ≤ Fintype.card SL := Fintype.card_le_of_injective f hf

open Ideal in
private theorem exists_root_of_cofinite_local_powers {K : Type*} [Field K] [NumberField K]
    {l : ℕ} (hl : l.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ l)
    {α β γ : ℤ} (hβ : β ≠ 0) (hγ : γ ≠ 0) (a : 𝓞 K) (ha : a ^ l = α)
    (N : ℕ) (hlocal : ∀ p ≥ N, p.Prime → ∃ n : ℕ,
      (γ : ZMod p) * (α : ZMod p) ^ n = (β : ZMod p)) :
    ∃ x : K, x ^ l = ((β * γ ^ (l - 1) : ℤ) : K) := by
  classical
  let instLocalAuto21 : NeZero l := ⟨hl.ne_zero⟩
  by_contra! hroot
  let b : ℤ := β * γ ^ (l - 1)
  have hb : b ≠ 0 := mul_ne_zero hβ (pow_ne_zero _ hγ)
  let g : K[X] := X ^ l - C (b : K)
  have hg : Irreducible g := irreducible_X_pow_sub_C_of_prime hl hroot
  let instLocalAuto22 : Fact (Irreducible g) := ⟨hg⟩
  let L := AdjoinRoot g
  let instLocalAuto23 : Module.Finite K L := (AdjoinRoot.powerBasis hg.ne_zero).finite
  let instLocalAuto24 : NumberField L := NumberField.of_module_finite K L
  have hz : (primitiveRoots l K).Nonempty := ⟨ζ, (mem_primitiveRoots hl.pos).2 hζ⟩
  let instLocalAuto25 : IsSplittingField K L g := isSplittingField_AdjoinRoot_X_pow_sub_C hz hg
  let instLocalAuto26 : IsGalois K L := isGalois_of_isSplittingField_X_pow_sub_C hz hg L
  have hdegree : Nat.card Gal(L/K) = l := by
    rw [IsGalois.card_aut_eq_finrank, finrank_of_isSplittingField_X_pow_sub_C hz hg L]
  have ht : (AdjoinRoot.root g : L) ^ l = (b : L) := by
    rw [root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq, map_intCast]
  let t : 𝓞 L := ⟨AdjoinRoot.root g, IsIntegral.of_pow hl.pos
    (ht.symm ▸ isIntegral_intCast (R := ℤ) (B := L) b)⟩
  have ht' : t ^ l = (b : 𝓞 L) := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_intCast]
    exact ht
  let M := max N (max l b.natAbs + 1)
  apply no_degreeOne_growth K L (Finset.range M)
  intro p hpS
  by_cases hp : p.Prime
  · have hpM : M ≤ p := by simpa using hpS
    have hlp : l < p := by
      have := le_max_left l b.natAbs
      have := le_max_right N (max l b.natAbs + 1)
      omega
    have hbp : b.natAbs < p := by
      have := le_max_right l b.natAbs
      have := le_max_right N (max l b.natAbs + 1)
      omega
    have hpb : ¬ (p : ℤ) ∣ b := by
      intro h
      exact (not_le_of_gt hbp) (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natCast_dvd.mp h))
    obtain ⟨n, hn⟩ := hlocal p ((le_max_left _ _).trans hpM) hp
    have hd : (p : ℤ) ∣ γ * α ^ n - β := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr hn
    apply degOneCount_le_of_split hp
    intro P hP hcard
    let instLocalAuto27 : P.IsPrime := hP.1
    let instLocalAuto28 : P.LiesOver (FrobeniusDensity.ratPrimeIdeal p) := hP.2
    have hmem : (γ : 𝓞 K) * (α : 𝓞 K) ^ n - β ∈ P := by
      have hm : γ * α ^ n - β ∈ P.under ℤ := by
        rw [← P.over_def (FrobeniusDensity.ratPrimeIdeal p)]
        exact Ideal.mem_span_singleton.mpr hd
      simpa [Ideal.under, Ideal.mem_comap] using hm
    let π := Ideal.Quotient.mk P
    have he : π (γ : 𝓞 K) * π (α : 𝓞 K) ^ n = π (β : 𝓞 K) := by
      simpa only [map_sub, map_mul, map_pow, sub_eq_zero] using
        (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    let u : 𝓞 K := (γ : 𝓞 K) * a ^ n
    have hu : u ^ l - (b : 𝓞 K) ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change π (u ^ l - (b : 𝓞 K)) = 0
      rw [map_sub, map_pow, sub_eq_zero]
      simp only [u, b, map_mul, map_pow, Int.cast_mul, Int.cast_pow]
      have hap : (π a) ^ l = π (α : 𝓞 K) := by rw [← map_pow, ha]
      rw [mul_pow, pow_right_comm (π a), hap]
      conv_lhs => rw [← Nat.sub_add_cancel hl.one_le, pow_succ, mul_assoc, he]
      exact mul_comm _ _
    have hpl : p.Coprime l := (hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hl.pos hlp)
    obtain ⟨hcount, hres⟩ := split_of_residue_power (K := K) (L := L) hp hpl hcard
      hζ.toInteger_isPrimitiveRoot ht' hpb
      (fun σ hσ => AlgEquiv.coe_toAlgHom_injective (AdjoinRoot.algHom_ext hσ)) u hu
    exact ⟨by simpa only [hcount, hdegree] using hl.two_le, hres⟩
  · simp [FrobeniusDensity.degOneCount_of_not_prime _ hp]

private theorem dvd_padicValRat_of_cyclotomic_power {l q : ℕ} (hl : l.Prime) [Fact q.Prime]
    [NeZero l] {d : ℚ} {x : CyclotomicField l ℚ}
    (hx : x ^ l = algebraMap ℚ (CyclotomicField l ℚ) d) :
    (l : ℤ) ∣ padicValRat q d := by
  let instLocalAuto29 : NeZero (l : ℚ) := ⟨by exact_mod_cast hl.ne_zero⟩
  let instLocalAuto30 : IsCyclotomicExtension {l} ℚ (CyclotomicField l ℚ) :=
    CyclotomicField.isCyclotomicExtension l ℚ
  have h := congrArg (Algebra.norm ℚ) hx
  rw [map_pow, Algebra.norm_algebraMap, IsCyclotomicExtension.Rat.finrank l (CyclotomicField l ℚ),
    Nat.totient_prime hl] at h
  have hv := congrArg (padicValRat q) h
  simp only [padicValRat.pow, Nat.cast_sub hl.one_le, Nat.cast_one] at hv
  refine ⟨padicValRat q d - padicValRat q (Algebra.norm ℚ x), ?_⟩
  linear_combination hv

private theorem valuations_proportional_of_cofinite_local_powers
    {α β γ : ℤ} (hβ : β ≠ 0) (hγ : γ ≠ 0) {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqα : padicValRat q (α : ℚ) ≠ 0)
    (N : ℕ) (hlocal : ∀ p ≥ N, p.Prime → ∃ n : ℕ,
      (γ : ZMod p) * (α : ZMod p) ^ n = (β : ZMod p)) :
    padicValRat q (α : ℚ) * padicValRat r ((β : ℚ) / γ) =
      padicValRat r (α : ℚ) * padicValRat q ((β : ℚ) / γ) := by
  let instLocalAuto31 : Fact q.Prime := ⟨hq⟩
  let instLocalAuto32 : Fact r.Prime := ⟨hr⟩
  let d := padicValRat q (α : ℚ) * padicValRat r ((β : ℚ) / γ) -
    padicValRat r (α : ℚ) * padicValRat q ((β : ℚ) / γ)
  obtain ⟨l, hlbig, hl⟩ :=
    Nat.exists_infinite_primes (max d.natAbs (padicValRat q (α : ℚ)).natAbs + 1)
  let instLocalAuto33 : NeZero l := ⟨hl.ne_zero⟩
  let instLocalAuto34 : NeZero (l : ℚ) := ⟨by exact_mod_cast hl.ne_zero⟩
  let F := CyclotomicField l ℚ
  let instLocalAuto35 : IsCyclotomicExtension {l} ℚ F :=
    CyclotomicField.isCyclotomicExtension l ℚ
  let instLocalAuto36 : NumberField F := IsCyclotomicExtension.numberField {l} ℚ F
  let ζ := IsCyclotomicExtension.zeta l ℚ F
  have hζ : IsPrimitiveRoot ζ l := IsCyclotomicExtension.zeta_spec l ℚ F
  have hnopow (y : F) : y ^ l ≠ (α : F) := by
    intro hy
    have hd := dvd_padicValRat_of_cyclotomic_power (q := q) hl
      (d := (α : ℚ)) (by simpa using hy)
    exact (not_le_of_gt (by omega : (padicValRat q (α : ℚ)).natAbs < l))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hqα) (Int.natCast_dvd.mp hd))
  let g : F[X] := X ^ l - C (α : F)
  have hg : Irreducible g := irreducible_X_pow_sub_C_of_prime hl hnopow
  let instLocalAuto37 : Fact (Irreducible g) := ⟨hg⟩
  let K := AdjoinRoot g
  let instLocalAuto38 : Module.Finite F K := (AdjoinRoot.powerBasis hg.ne_zero).finite
  let instLocalAuto39 : NumberField K := NumberField.of_module_finite F K
  have hz : (primitiveRoots l F).Nonempty := ⟨ζ, (mem_primitiveRoots hl.pos).2 hζ⟩
  let instLocalAuto40 : IsSplittingField F K g := isSplittingField_AdjoinRoot_X_pow_sub_C hz hg
  let instLocalAuto41 : IsGalois F K := isGalois_of_isSplittingField_X_pow_sub_C hz hg K
  let a : K := AdjoinRoot.root g
  have ha : a ^ l = algebraMap F K (α : F) := by
    dsimp only [a, g]
    rw [root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq]
  have ha' : a ^ l = (α : K) := by simpa using ha
  let aInt : 𝓞 K := ⟨a, IsIntegral.of_pow hl.pos
    (ha'.symm ▸ isIntegral_intCast (R := ℤ) (B := K) α)⟩
  have haInt : aInt ^ l = (α : 𝓞 K) := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_intCast]
    exact ha'
  let b : ℤ := β * γ ^ (l - 1)
  obtain ⟨x, hx : x ^ l = (b : K)⟩ :=
    exists_root_of_cofinite_local_powers hl ((hζ.map_of_injective (algebraMap F K).injective))
      hβ hγ aInt haInt N hlocal
  have hx0 : x ≠ 0 := by
    intro he
    rw [he, zero_pow hl.ne_zero, eq_comm, Int.cast_eq_zero] at hx
    exact mul_ne_zero hβ (pow_ne_zero _ hγ) hx
  let z := algebraMap F K ζ
  have hz' : IsPrimitiveRoot z l := hζ.map_of_injective (algebraMap F K).injective
  let e := autEquivZmod hg K hζ
  let σ : Gal(K/F) := e.symm (Multiplicative.ofAdd 1)
  have hσa : σ a = z * a := by
    simpa [σ, e, z, Algebra.smul_def] using autEquivZmod_symm_apply_natCast hg K ha hζ 1
  have hrx : (σ x / x) ^ l = 1 := by
    rw [div_pow, ← map_pow, hx, map_intCast, div_self]
    exact hx ▸ pow_ne_zero _ hx0
  obtain ⟨i, -, hi⟩ := hz'.eq_pow_of_pow_eq_one hrx
  have hσx := (div_eq_iff hx0).mp hi.symm
  have hfix : σ (x / a ^ i) = x / a ^ i := by
    rw [map_div₀, map_pow, hσx, hσa, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero _ (hz'.ne_zero hl.ne_zero))]
  have hgen (τ : Gal(K/F)) : τ = σ ^ (e τ).toAdd.val := by
    apply e.injective
    have hσ : e σ = Multiplicative.ofAdd (1 : ZMod l) := e.apply_symm_apply _
    rw [map_pow, hσ]
    apply Multiplicative.toAdd.injective
    simp
  have hfixAll (τ : Gal(K/F)) : τ (x / a ^ i) = x / a ^ i := by
    rw [hgen τ]
    generalize (e τ).toAdd.val = m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hfix]
  obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (x / a ^ i)).2 hfixAll
  let c : ℚ := (b : ℚ) / (α : ℚ) ^ i
  have hy' : y ^ l = algebraMap ℚ F c := by
    apply (algebraMap F K).injective
    rw [map_pow, hy, div_pow, pow_right_comm a, ha, hx]
    simp [c, map_pow]
  have hα0 : (α : ℚ) ≠ 0 := by
    intro h
    exact hqα (by simp [h])
  have hβ0 : (β : ℚ) ≠ 0 := by exact_mod_cast hβ
  have hγ0 : (γ : ℚ) ≠ 0 := by exact_mod_cast hγ
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero hβ (pow_ne_zero (l - 1) hγ)
  have hdvd (p : ℕ) [Fact p.Prime] :
      (l : ℤ) ∣ padicValRat p ((β : ℚ) / γ) - i * padicValRat p (α : ℚ) := by
    obtain ⟨k, hk⟩ := dvd_padicValRat_of_cyclotomic_power (q := p) hl hy'
    change padicValRat p ((b : ℚ) / (α : ℚ) ^ i) = _ at hk
    rw [padicValRat.div hb0 (pow_ne_zero i hα0)] at hk
    dsimp only [b] at hk
    push_cast at hk
    rw [padicValRat.mul hβ0 (pow_ne_zero (l - 1) hγ0)] at hk
    simp only [padicValRat.pow, Nat.cast_sub hl.one_le, Nat.cast_one] at hk
    refine ⟨k - padicValRat p (γ : ℚ), ?_⟩
    rw [padicValRat.div hβ0 hγ0]
    linear_combination hk
  have hd : (l : ℤ) ∣ d := by
    have h₁ := (hdvd r).mul_left (padicValRat q (α : ℚ))
    have h₂ := (hdvd q).mul_left (padicValRat r (α : ℚ))
    convert dvd_sub h₁ h₂ using 1
    dsimp only [d]
    ring
  have hd0 : d = 0 := by
    by_contra hne
    exact (not_le_of_gt (by omega : d.natAbs < l))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hd))
  exact sub_eq_zero.mp hd0

private theorem natAbs_eq_of_valuations {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ p : ℕ, p.Prime → padicValRat p (x : ℚ) = padicValRat p (y : ℚ)) :
    x.natAbs = y.natAbs := by
  apply Nat.eq_of_factorization_eq (Int.natAbs_ne_zero.mpr hx) (Int.natAbs_ne_zero.mpr hy)
  intro p
  by_cases hp : p.Prime
  · simpa [padicValInt, Nat.factorization_def _ hp] using h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem natAbs_mul_pow_eq_of_valuations {α β γ : ℤ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (A r s : ℕ)
    (h : ∀ p : ℕ, p.Prime → (A : ℤ) * padicValRat p ((β : ℚ) / γ) =
      ((r : ℤ) - s) * padicValRat p (α : ℚ)) :
    (β ^ A * α ^ s).natAbs = (γ ^ A * α ^ r).natAbs := by
  apply natAbs_eq_of_valuations (mul_ne_zero (pow_ne_zero _ hβ) (pow_ne_zero _ hα))
    (mul_ne_zero (pow_ne_zero _ hγ) (pow_ne_zero _ hα))
  intro p hp
  let instLocalAuto42 : Fact p.Prime := ⟨hp⟩
  have hα' : (α : ℚ) ≠ 0 := by exact_mod_cast hα
  have hβ' : (β : ℚ) ≠ 0 := by exact_mod_cast hβ
  have hγ' : (γ : ℚ) ≠ 0 := by exact_mod_cast hγ
  have he := h p hp
  rw [padicValRat.div hβ' hγ'] at he
  push_cast
  rw [padicValRat.mul (pow_ne_zero _ hβ') (pow_ne_zero _ hα'),
    padicValRat.mul (pow_ne_zero _ hγ') (pow_ne_zero _ hα')]
  simp only [padicValRat.pow]
  linear_combination he

private theorem exists_large_prime_pow_eq_one_odd {α : ℤ} (hα : 1 < α.natAbs) (N : ℕ) :
    ∃ p m : ℕ, N < p ∧ 2 < p ∧ p.Prime ∧ Odd m ∧ (α : ZMod p) ^ m = 1 := by
  let m := 2 * (N + 7) + 1
  have hm : Odd m := ⟨N + 7, by simp [m, two_mul]⟩
  have hsign : α = (α.natAbs : ℤ) ∨ α = -(α.natAbs : ℤ) := by omega
  rcases hsign with ha | ha
  · obtain ⟨p, hp, horder, hbig⟩ := exists_prime_order_natCast hα (m := m) (by omega)
    refine ⟨p, m, by omega, by omega, hp, hm, ?_⟩
    rw [ha, Int.cast_natCast, ← horder]
    exact pow_orderOf_eq_one _
  · obtain ⟨p, hp, horder, hbig⟩ := exists_prime_order_natCast hα (m := 2 * m) (by omega)
    let instLocalAuto43 : Fact p.Prime := ⟨hp⟩
    have hsq : ((α.natAbs : ZMod p) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm m, ← horder]
      exact pow_orderOf_eq_one _
    have hne : (α.natAbs : ZMod p) ^ m ≠ 1 := by
      intro h
      have hd := orderOf_dvd_of_pow_eq_one h
      rw [horder] at hd
      exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hd
    have hneg : (α.natAbs : ZMod p) ^ m = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne
    refine ⟨p, m, by omega, by omega, hp, hm, ?_⟩
    calc
      (α : ZMod p) ^ m = (- (α.natAbs : ZMod p)) ^ m := by
        simpa only [Int.cast_neg, Int.cast_natCast] using
          congrArg (fun z : ℤ => (z : ZMod p) ^ m) ha
      _ = 1 := by rw [hm.neg_pow, hneg, neg_neg]

private theorem false_of_proportional_valuations {α β γ : ℤ} (hα : α ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (ha : 1 < α.natAbs)
    (h : ∀ k : ℕ, β ≠ γ * α ^ k ∧ β * α ^ k ≠ γ)
    (N : ℕ) (hlocal : ∀ p ≥ N, p.Prime → ∃ n : ℕ,
      (γ : ZMod p) * (α : ZMod p) ^ n = (β : ZMod p))
    {A : ℕ} (hA : 0 < A) (B : ℤ)
    (hval : ∀ p : ℕ, p.Prime → (A : ℤ) * padicValRat p ((β : ℚ) / γ) =
      B * padicValRat p (α : ℚ)) : False := by
  let r := B.toNat
  let s := (-B).toNat
  have hrs : (r : ℤ) - s = B := by omega
  have habs := natAbs_mul_pow_eq_of_valuations hα hβ hγ A r s (by simpa [hrs] using hval)
  let m := A * (max N γ.natAbs + 7)
  have hle : max N γ.natAbs + 7 ≤ m := by
    have he : 1 * (max N γ.natAbs + 7) ≤ m := Nat.mul_le_mul_right _ hA
    simpa only [one_mul] using he
  have hm : 6 < m := by omega
  obtain ⟨p, hp, hord, hpbig⟩ := exists_prime_order_natCast ha (m := 2 * m) (by omega)
  have hmN : max N γ.natAbs < m := by omega
  let instLocalAuto44 : Fact p.Prime := ⟨hp⟩
  have hgmod : (γ : ZMod p) ≠ 0 := by
    intro he
    have hd := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd γ p).mp he)
    exact (not_le_of_gt (by omega : γ.natAbs < p)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hγ) hd)
  let a := (α : ZMod p) ^ 2
  have hsquare : a = (α.natAbs : ZMod p) ^ 2 := by
    rcases (show α = (α.natAbs : ℤ) ∨ α = -(α.natAbs : ℤ) by omega) with he | he
    · simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod p) ^ 2) he
    · calc
        a = (- (α.natAbs : ZMod p)) ^ 2 := by
          simpa only [Int.cast_neg, Int.cast_natCast] using
            congrArg (fun z : ℤ => (z : ZMod p) ^ 2) he
        _ = _ := neg_sq _
  have haord : orderOf a = m := by
    rw [hsquare, orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0)
      (by rw [hord]; exact dvd_mul_right 2 m), hord]
    omega
  obtain ⟨n, hn⟩ := hlocal p (by omega) hp
  have hrel : (β : ZMod p) ^ 2 = (γ : ZMod p) ^ 2 * a ^ n := by
    dsimp only [a]
    rw [← hn, mul_pow, pow_right_comm (α : ZMod p)]
  have hsq : ((β : ZMod p) ^ A * (α : ZMod p) ^ s) ^ 2 =
      ((γ : ZMod p) ^ A * (α : ZMod p) ^ r) ^ 2 := by
    have hz : (β ^ A * α ^ s) ^ 2 = (γ ^ A * α ^ r) ^ 2 := by
      rcases Int.natAbs_eq_natAbs_iff.mp habs with he | he
      · rw [he]
      · rw [he, neg_sq]
    have hc := congrArg (Int.castRingHom (ZMod p)) hz
    simpa only [map_pow, map_mul, Int.coe_castRingHom] using hc
  have hh : a ^ (n * A + s) = a ^ r := by
    rw [mul_pow, mul_pow, pow_right_comm (β : ZMod p) A 2, pow_right_comm (γ : ZMod p) A 2,
      pow_right_comm (α : ZMod p) s 2, pow_right_comm (α : ZMod p) r 2] at hsq
    change ((β : ZMod p) ^ 2) ^ A * a ^ s = ((γ : ZMod p) ^ 2) ^ A * a ^ r at hsq
    rw [hrel, mul_pow, ← pow_mul a, mul_assoc, ← pow_add] at hsq
    exact mul_left_cancel₀ (pow_ne_zero A (pow_ne_zero 2 hgmod)) hsq
  have hmod : n * A + s ≡ r [MOD m] := by
    rw [← haord]
    have hfin : IsOfFinOrder a := orderOf_pos_iff.mp (haord.symm ▸ (by omega : 0 < m))
    exact hfin.pow_eq_pow_iff_modEq.mp hh
  have hdvd : (A : ℤ) ∣ B := by
    have hd : A ∣ m := dvd_mul_right A _
    have hz := (hmod.of_dvd hd).dvd
    have hh' := dvd_add hz (dvd_mul_left (A : ℤ) (n : ℤ))
    convert hh' using 1
    push_cast
    omega
  obtain ⟨k, hk⟩ := hdvd
  have hkval (q : ℕ) (hq : q.Prime) :
      padicValRat q ((β : ℚ) / γ) = k * padicValRat q (α : ℚ) := by
    apply mul_left_cancel₀ (by exact_mod_cast hA.ne' : (A : ℤ) ≠ 0)
    simpa [hk, mul_assoc] using hval q hq
  let i := k.toNat
  let j := (-k).toNat
  have hij : (i : ℤ) - j = k := by omega
  have hmag := natAbs_mul_pow_eq_of_valuations hα hβ hγ 1 i j (fun p hp => by
    simpa only [Int.natCast_one, one_mul, hij] using hkval p hp)
  simp only [pow_one] at hmag
  rcases Int.natAbs_eq_natAbs_iff.mp hmag with hpos | hneg
  · by_cases hk0 : 0 ≤ k
    · have hj0 : j = 0 := by omega
      exact (h i).1 (by simpa [hj0] using hpos)
    · have hi0 : i = 0 := by omega
      exact (h j).2 (by simpa [hi0] using hpos)
  · obtain ⟨q, t, hqbig, hq2, hq, htodd, ht⟩ :=
      exists_large_prime_pow_eq_one_odd ha (max N γ.natAbs)
    let instLocalAuto45 : Fact q.Prime := ⟨hq⟩
    have hg : (γ : ZMod q) ≠ 0 := by
      intro he
      have hd := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd γ q).mp he)
      exact (not_le_of_gt (by omega : γ.natAbs < q)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hγ) hd)
    obtain ⟨n', hn'⟩ := hlocal q (by omega) hq
    have he := congrArg (Int.castRingHom (ZMod q)) hneg
    change ((β * α ^ j : ℤ) : ZMod q) = ((-(γ * α ^ i) : ℤ) : ZMod q) at he
    push_cast at he
    rw [← hn', mul_assoc, ← mul_neg, ← pow_add] at he
    have hpow := congrArg (fun y : ZMod q => y ^ t) (mul_left_cancel₀ hg he)
    simp only [htodd.neg_pow, pow_right_comm _ _ t, ht, one_pow] at hpow
    have hz : (2 : ZMod q) = 0 := by linear_combination hpow
    have hd : q ∣ 2 := by simpa using (ZMod.natCast_eq_zero_iff 2 q).mp hz
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hq2) hd

@[expose] public section

/-- **Infinitely many primes avoid $\gamma \alpha^n - \beta$.** Let $\alpha, \beta, \gamma$ be
nonzero integers such that $\beta \ne \gamma \alpha^k$ and $\beta \alpha^k \ne \gamma$ for every
natural number $k$, that is, $\beta / \gamma$ is not $\alpha^k$ for any integer $k$. Then there
are infinitely many primes $p$ such that $p$ divides none of the integers $\gamma \alpha^n - \beta$
with $n \ge 1$.

Source: Sayak Sengupta, *Locally Nilpotent Polynomials over Z*, INTEGERS 24 (2024),
Article A13, Lemma 3.2. -/
public theorem infinite_primes_not_dvd_mul_pow_sub (α β γ : ℤ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) (h : ∀ k : ℕ, β ≠ γ * α ^ k ∧ β * α ^ k ≠ γ) :
    {p : ℕ | p.Prime ∧ ∀ n : ℕ, 0 < n → ¬ (p : ℤ) ∣ γ * α ^ n - β}.Infinite := by
  classical
  by_contra hf
  have hf' : {p : ℕ | p.Prime ∧ ∀ n : ℕ, 0 < n → ¬ (p : ℤ) ∣ γ * α ^ n - β}.Finite :=
    Set.not_infinite.mp hf
  obtain ⟨M, hM⟩ := hf'.bddAbove
  let N := M + 1
  have hlocal (p : ℕ) (hpN : N ≤ p) (hp : p.Prime) :
      ∃ n : ℕ, (γ : ZMod p) * (α : ZMod p) ^ n = (β : ZMod p) := by
    have hm : p ∉ {p : ℕ | p.Prime ∧ ∀ n : ℕ, 0 < n → ¬ (p : ℤ) ∣ γ * α ^ n - β} :=
      fun he => (not_le_of_gt (by omega : M < p)) (hM he)
    simp only [Set.mem_ofPred_eq, hp, true_and, not_forall, not_not] at hm
    obtain ⟨n, _, hn⟩ := hm
    refine ⟨n, sub_eq_zero.mp ?_⟩
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hn
  by_cases ha : 1 < α.natAbs
  · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : α.natAbs ≠ 1)
    let instLocalAuto46 : Fact q.Prime := ⟨hq⟩
    let A := multiplicity q α.natAbs
    have hA := one_le_multiplicity_of_dvd (Int.natAbs_ne_zero.mpr hα) hqd
    let B := padicValRat q ((β : ℚ) / γ)
    have hqα : padicValRat q (α : ℚ) = (A : ℤ) := by simp [padicValInt, A]
    have hApos : 0 < A := hA
    apply false_of_proportional_valuations hα hβ hγ ha h N hlocal hApos B
    intro p hp
    have he := valuations_proportional_of_cofinite_local_powers hβ hγ hq hp
      (by rw [hqα]; exact_mod_cast hApos.ne') N hlocal
    simpa only [hqα, B, mul_comm (padicValRat p (α : ℚ))] using he
  · have hu : α = 1 ∨ α = -1 := by omega
    obtain ⟨p, hbig, hp⟩ :=
      Nat.exists_infinite_primes (max N (max (γ - β).natAbs (-γ - β).natAbs) + 1)
    obtain ⟨n, hn⟩ := hlocal p (by omega) hp
    have hp' : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → (z : ZMod p) ≠ 0 := by
      intro z hz hlt hzero
      exact (not_le_of_gt hlt) (Nat.le_of_dvd (Int.natAbs_pos.mpr hz)
        (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hzero)))
    have h₁ : γ - β ≠ 0 := by have := (h 0).1; simp only [pow_zero, mul_one] at this; omega
    have hn₁ : (γ : ZMod p) ≠ β := fun he =>
      hp' (γ - β) h₁ (by omega) (by simpa only [Int.cast_sub, sub_eq_zero] using he)
    rcases hu with rfl | rfl
    · exact hn₁ (by simpa using hn)
    · have h₂ : -γ - β ≠ 0 := by have := (h 1).1; simp at this; omega
      rcases Nat.even_or_odd n with he | ho
      · exact hn₁ (by simpa [he.neg_one_pow] using hn)
      · apply hp' (-γ - β) h₂ (by omega)
        simpa [ho.neg_one_pow, sub_eq_zero] using hn

end

end MetaMathlibExt
