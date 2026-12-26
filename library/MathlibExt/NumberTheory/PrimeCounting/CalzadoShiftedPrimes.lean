/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Primorial
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import MathlibExt.NumberTheory.SelbergLambdaSquaredBound
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Sifting shifted primes in a progression

Sieve the values of `n(n + a)` for `n ≡ -a` modulo `ℓ`. The two forbidden residues
coincide precisely at primes dividing `a`. With primes up to `Y`, the mean logarithm
of a divisor in the Selberg denominator is at most `16 log Y`, so truncating at `Y^32`
keeps at least half the mass. We take `Y = ⌊x^(1/1536)⌋` so the sieve error `Y^(32 * 12)`
is at most `x^(1/4)`, even when `ℓ` reaches `x^(1/2)`.
-/

open Finset Filter Real MathlibExt.SelbergSieve

namespace MetaMathlibExt
namespace calzado_shifted_primes_sifted_multiple_le

noncomputable section

private def roots (a : ℤ) (d : ℕ) [NeZero d] : Finset (ZMod d) :=
  univ.filter fun r => r * (r + a) = 0

private def density (a : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun d => if h : d = 0 then 0 else
    letI : NeZero d := ⟨h⟩
    ((roots a d).card : ℝ) / d, by simp⟩

private lemma density_apply (a : ℤ) (d : ℕ) [NeZero d] :
    density a d = ((roots a d).card : ℝ) / d := by
  simp [density, NeZero.ne d]

private lemma roots_card_mul (a : ℤ) {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    (roots a (m * n)).card = (roots a m).card * (roots a n).card := by
  rw [← card_product]
  apply card_equiv (ZMod.chineseRemainder h).toEquiv
  intro r
  simp only [roots, mem_product, mem_filter, mem_univ, true_and, RingEquiv.toEquiv_eq_coe,
    RingEquiv.coe_toEquiv]
  rw [← (ZMod.chineseRemainder h).map_eq_zero_iff, map_mul, map_add, map_intCast]
  simp [Prod.ext_iff]

private lemma density_mult (a : ℤ) : (density a).IsMultiplicative := by
  constructor
  · rw [density_apply]
    have he : roots a 1 = univ := by ext; simp [roots, Subsingleton.elim (_ : ZMod 1) 0]
    simp [he]
  intro m n h
  obtain rfl | hm := eq_or_ne m 0
  · simp
  obtain rfl | hn := eq_or_ne n 0
  · simp
  let : NeZero m := ⟨hm⟩
  let : NeZero n := ⟨hn⟩
  rw [density_apply, density_apply, density_apply, roots_card_mul a h, Nat.cast_mul,
    Nat.cast_mul, div_mul_div_comm]

private lemma density_prime (a : ℤ) {p : ℕ} (hp : p.Prime) :
    density a p = (if (p : ℤ) ∣ a then 1 else 2) / (p : ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  have he : roots a p = {0, -(a : ZMod p)} := by
    ext r
    simp [roots, mul_eq_zero, eq_neg_iff_add_eq_zero]
  rw [density_apply, he]
  split_ifs with ha
  · simp [(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr ha]
  · have hne : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
    simp [hne]

private lemma density_bounds {a : ℤ} (ha : Even a) {p : ℕ} (hp : p.Prime) :
    0 < density a p ∧ density a p < 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [density_prime a hp, div_lt_one hp']
  split_ifs with h
  · exact ⟨by positivity, by exact_mod_cast hp.one_lt⟩
  have hne : p ≠ 2 := by rintro rfl; exact h (by simpa using even_iff_two_dvd.mp ha)
  exact ⟨by positivity, by exact_mod_cast lt_of_le_of_ne hp.two_le hne.symm⟩

private def progression (a : ℤ) (N ℓ : ℕ) : Finset ℕ :=
  (range N).filter fun n => (ℓ : ℤ) ∣ (n : ℤ) + a

private def value (a : ℤ) (n : ℕ) : ℕ := ((n : ℤ) * (n + a)).natAbs

private def sieve (a : ℤ) (ha : Even a) (N ℓ Y : ℕ) : BoundingSieve where
  support := (progression a N ℓ).image (value a)
  prodPrimes := ∏ p ∈ Y.primesLE, p
  prodPrimes_squarefree := squarefree_primorial Y
  weights t := ((progression a N ℓ).filter fun n => value a n = t).card
  weights_nonneg _ := Nat.cast_nonneg _
  totalMass := (N : ℝ) / ℓ
  nu := density a
  nu_mult := density_mult a
  nu_pos_of_prime _ hp _ := (density_bounds ha hp).1
  nu_lt_one_of_prime _ hp _ := (density_bounds ha hp).2

private lemma sieve_count (a : ℤ) (ha : Even a) (N ℓ Y : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    (∑ t ∈ (sieve a ha N ℓ Y).support, if P t then (sieve a ha N ℓ Y).weights t else 0) =
      (((progression a N ℓ).filter fun n => P (value a n)).card : ℝ) := by
  let S := progression a N ℓ
  have hm : ∀ n ∈ S, value a n ∈ S.image (value a) := fun n hn => mem_image_of_mem _ hn
  rw [← sum_boole, ← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro t _
  trans ∑ _n ∈ S.filter (fun n => value a n = t), if P t then (1 : ℝ) else 0
  · simp [sum_ite_irrel, sieve, S]
  · exact sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]

/-- Counting a union of residue classes costs at most one unit per class. -/
private lemma class_error {d : ℕ} [NeZero d] (N : ℕ) (A : Finset (ZMod d)) :
    |(((range N).filter fun n : ℕ => (n : ZMod d) ∈ A).card : ℝ) - A.card * ((N : ℝ) / d)| ≤
      A.card := by
  have hm : Set.MapsTo (fun n : ℕ => (n : ZMod d))
      ↑((range N).filter fun n : ℕ => (n : ZMod d) ∈ A) ↑A := fun _ hn => (mem_filter.mp hn).2
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  conv_lhs =>
    arg 1
    rhs
    rw [← nsmul_eq_mul, ← sum_const]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _r ∈ A, (1 : ℝ)) _ (by simp)
  refine sum_le_sum fun r hr => ?_
  have he : ((range N).filter fun n : ℕ => (n : ZMod d) ∈ A).filter
      (fun n : ℕ => (n : ZMod d) = r) = (range N).filter fun n => n ≡ r.val [MOD d] := by
    ext n
    simp only [mem_filter, ← ZMod.natCast_eq_natCast_iff n r.val d, ZMod.natCast_zmod_val]
    grind
  rw [he, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card N (NeZero.pos d)]
  have h₁ := Nat.lt_floor_add_one ((N : ℝ) / d)
  rw [Nat.floor_div_eq_div] at h₁
  have h₂ : ((N / d : ℕ) : ℝ) ≤ N / (d : ℝ) := Nat.cast_div_le
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

private lemma remainder_bound {a : ℤ} (ha : Even a) {N ℓ Y d : ℕ} (hℓ : ℓ.Prime)
    (hY : Y < ℓ) (hd : d ∣ (sieve a ha N ℓ Y).prodPrimes) :
    |(sieve a ha N ℓ Y).rem d| ≤ (d : ℝ) := by
  let : NeZero d := ⟨ne_zero_of_dvd_ne_zero (squarefree_primorial Y).ne_zero hd⟩
  let : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hcop : ℓ.Coprime d := by
    apply Nat.Coprime.of_dvd_right hd
    change ℓ.Coprime (∏ p ∈ Y.primesLE, p)
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact (Nat.coprime_primes hℓ hpr).mpr (hle.trans_lt hY).ne'
  let e := ZMod.chineseRemainder hcop
  let A := ({-(a : ZMod ℓ)} ×ˢ roots a d).map e.symm.toEquiv.toEmbedding
  have hc : A.card = (roots a d).card := by simp [A]
  have he : ((range N).filter fun n : ℕ => (n : ZMod (ℓ * d)) ∈ A) =
      (progression a N ℓ).filter fun n => d ∣ value a n := by
    ext n
    have hm : (n : ZMod (ℓ * d)) ∈ A ↔ e n ∈ ({-(a : ZMod ℓ)} ×ˢ roots a d) := by
      simp [A]
    simp only [mem_filter, hm, map_natCast, mem_product, mem_singleton, roots, mem_univ,
      true_and, Prod.fst_natCast, Prod.snd_natCast, eq_neg_iff_add_eq_zero, progression,
      value, ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add,
      Int.cast_natCast, Int.cast_mul, and_assoc]
  have h := class_error N A
  rw [he, hc, Nat.cast_mul] at h
  rw [BoundingSieve.rem, BoundingSieve.multSum, sieve_count]
  change |(_ : ℝ) - density a d * ((N : ℝ) / ℓ)| ≤ _
  rw [density_apply, div_mul_div_comm, mul_comm (d : ℝ), mul_div_assoc]
  exact h.trans (by exact_mod_cast ((card_le_univ (roots a d)).trans_eq (ZMod.card d)))

private def odds (a : ℤ) (p : ℕ) : ℝ := density a p * (1 - density a p)⁻¹

private lemma odds_pos {a : ℤ} (ha : Even a) {p : ℕ} (hp : p.Prime) : 0 < odds a p :=
  mul_pos (density_bounds ha hp).1 (inv_pos.mpr (sub_pos.mpr (density_bounds ha hp).2))

private lemma one_add_odds {a : ℤ} (ha : Even a) {p : ℕ} (hp : p.Prime) :
    1 + odds a p = (1 - density a p)⁻¹ := by
  have h := sub_pos.mpr (density_bounds ha hp).2
  unfold odds
  field_simp
  ring

/-- The ordinary Euler product contains the harmonic sum through `Y`. -/
private lemma harmonic_le_product (Y : ℕ) :
    log ((Y : ℝ) + 1) ≤ ∏ p ∈ Y.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
  let f : ℕ →* ℝ := ⟨⟨fun n => (n : ℝ)⁻¹, by simp⟩, by intros; simp [mul_comm]⟩
  have hn : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    simpa [f, Real.norm_eq_abs] using inv_lt_one_of_one_lt₀ h
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hn Y.primesLE).2
  rw [filter_true_of_mem (fun _ hp => Nat.prime_of_mem_primesLE hp)] at hs
  have hm : ∀ n ∈ Icc 1 Y, n ∈ Nat.factoredNumbers Y.primesLE := by
    intro n hn'
    obtain ⟨hn₀, hnY⟩ := mem_Icc.mp hn'
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (by omega)
    intro p hp
    obtain ⟨hpr, hd, -⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn₀ hd).trans hnY, hpr⟩
  have hl := log_add_one_le_harmonic Y
  rw [harmonic_eq_sum_Icc] at hl
  push_cast at hl
  apply hl.trans
  change ∑ n ∈ Icc 1 Y, f n ≤ _
  rw [← sum_subtype_of_mem f hm]
  exact sum_le_hasSum _ (fun i _ => by change 0 ≤ ((i.val : ℕ) : ℝ)⁻¹; positivity) hs

/-- Each prime dividing `a` costs at most a factor `p` in the comparison with the
square of the ordinary Euler product. -/
private lemma product_lower {a : ℤ} (ha : Even a) (ha0 : a ≠ 0) (Y : ℕ) :
    log ((Y : ℝ) + 1) ^ 2 ≤ a.natAbs * ∏ p ∈ Y.primesLE, (1 + odds a p) := by
  let c (p : ℕ) : ℝ := if (p : ℤ) ∣ a then p else 1
  have hcost : ∏ p ∈ Y.primesLE, c p ≤ (a.natAbs : ℝ) := by
    unfold c
    rw [← prod_filter, ← Nat.cast_prod]
    have hsub : Y.primesLE.filter (fun p : ℕ => (p : ℤ) ∣ a) ⊆ a.natAbs.primeFactors := by
      intro p hp
      obtain ⟨hp, hpa⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp, Int.natCast_dvd.mp hpa,
        Int.natAbs_ne_zero.mpr ha0⟩
    exact Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr ha0)
      ((prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd _)))
  refine (pow_le_pow_left₀ (log_nonneg (by simp)) (harmonic_le_product Y) 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcost (prod_nonneg fun p hp =>
    (add_pos zero_lt_one (odds_pos ha (Nat.prime_of_mem_primesLE hp))).le))
  rw [← prod_pow, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun p hp => ?_
  have hpr := Nat.prime_of_mem_primesLE hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hi : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
  have hd := sub_pos.mpr (density_bounds ha hpr).2
  rw [one_add_odds ha hpr, inv_pow, ← one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (sq_pos_of_pos hi) hd, one_mul, density_prime a hpr]
  unfold c
  split_ifs
  · rw [one_div]
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < p by linarith)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    field_simp
    nlinarith
  · rw [one_mul]
    simp only [div_eq_mul_inv]
    nlinarith [sq_nonneg (p : ℝ)⁻¹]

/-- The mean logarithm of a squarefree product under normalized Selberg weights is
`∑ ν(p) log p`, since each prime occurs independently with probability `ν(p)`. -/
private lemma log_moment {a : ℤ} (ha : Even a) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    (∑ t ∈ S.powerset, (∏ p ∈ t, odds a p) * ∑ p ∈ t, log p) =
      (∏ p ∈ S, (1 + odds a p)) * ∑ p ∈ S, density a p * log p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hpr := hS p (mem_insert_self _ _)
    have hterm (t : Finset ℕ) (ht : t ∈ S.powerset) :
        (∏ q ∈ insert p t, odds a q) * (∑ q ∈ insert p t, log q) =
        odds a p * log p * (∏ q ∈ t, odds a q) +
          odds a p * ((∏ q ∈ t, odds a q) * ∑ q ∈ t, log q) := by
      have hpt : p ∉ t := fun h => hp (mem_powerset.mp ht h)
      rw [prod_insert hpt, sum_insert hpt]
      ring
    have hid : (1 + odds a p) * density a p = odds a p := by
      rw [one_add_odds ha hpr, mul_comm]; rfl
    rw [sum_powerset_insert hp, sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← prod_one_add, ih (fun q hq => hS q (mem_insert_of_mem hq)), prod_insert hp,
      sum_insert hp]
    linear_combination -(log p * ∏ q ∈ S, (1 + odds a q)) * hid

private lemma truncated_product {a : ℤ} (ha : Even a) {Y : ℕ} (hY : 1 < Y) :
    (∏ p ∈ Y.primesLE, (1 + odds a p)) ≤
      2 * ∑ t ∈ Y.primesLE.powerset with (∏ p ∈ t, p) ≤ Y ^ 32, ∏ p ∈ t, odds a p := by
  have hlog : 0 < log Y := log_pos (by exact_mod_cast hY)
  have hm : (∑ p ∈ Y.primesLE, density a p * log p) ≤ 16 * log Y := by
    calc
      _ ≤ 2 * ∑ p ∈ Y.primesLE, log p / p := by
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        rw [density_prime a (Nat.prime_of_mem_primesLE hp), div_mul_eq_mul_div,
          ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by split_ifs <;> norm_num) (log_natCast_nonneg p)) (Nat.cast_nonneg p)
      _ ≤ _ := by linarith [Nat.sum_primesLE_log_div_le Y]
  let W := ∏ p ∈ Y.primesLE, (1 + odds a p)
  have hw : 0 ≤ W := prod_nonneg fun p hp =>
    (add_pos zero_lt_one (odds_pos ha (Nat.prime_of_mem_primesLE hp))).le
  apply le_of_mul_le_mul_left _ (show 0 < 16 * log Y by positivity)
  calc
    _ ≤ 32 * log Y * W - W * (∑ p ∈ Y.primesLE, density a p * log p) := by
      change 16 * log Y * W ≤ _
      linarith [mul_le_mul_of_nonneg_left hm hw]
    _ ≤ _ := by
      dsimp only [W]
      rw [← log_moment ha _ (fun _ hp => Nat.prime_of_mem_primesLE hp), prod_one_add,
        mul_sum, ← sum_sub_distrib, sum_filter, ← mul_assoc, mul_sum]
      refine sum_le_sum fun t ht => ?_
      have ht' (p) (hp : p ∈ t) := Nat.prime_of_mem_primesLE (mem_powerset.mp ht hp)
      have hw' := prod_nonneg (s := t) fun p hp => (odds_pos ha (ht' p hp)).le
      split_ifs with h
      · linarith [mul_nonneg hw' (sum_nonneg (s := t) fun p _ => log_natCast_nonneg p)]
      · have hl := log_le_log (by positivity : 0 < ((Y ^ 32 : ℕ) : ℝ)) (Nat.cast_le.mpr
          (le_of_not_ge h))
        rw [Nat.cast_pow, log_pow, Nat.cast_prod, log_prod (fun p hp =>
          Nat.cast_ne_zero.mpr (ht' p hp).ne_zero)] at hl
        norm_num at hl
        linarith [mul_le_mul_of_nonneg_left hl hw']

private lemma level_lower {a : ℤ} (ha : Even a) (ha0 : a ≠ 0) (N ℓ : ℕ) {Y : ℕ}
    (hY : 1 < Y) :
    log ((Y : ℝ) + 1) ^ 2 ≤ 2 * a.natAbs * levelSum (sieve a ha N ℓ Y) (Y ^ 32) := by
  let s := sieve a ha N ℓ Y
  let T := Y.primesLE.powerset.filter (fun t => (∏ p ∈ t, p) ≤ Y ^ 32)
  let d (t : Finset ℕ) := ∏ p ∈ t, p
  have hsub (t) (ht : t ∈ T) := mem_powerset.mp (mem_filter.mp ht).1
  have hd (t) (ht : t ∈ T) : d t ∣ s.prodPrimes :=
    prod_dvd_prod_of_subset _ _ (fun p => p) (hsub t ht)
  have hf (t) (ht : t ∈ T) : (d t).primeFactors = t :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primesLE (hsub t ht hp)
  have hle : (∑ t ∈ T, ∏ p ∈ t, odds a p) ≤ levelSum s (Y ^ 32) := by
    unfold levelSum
    apply sum_le_sum_of_injOn d
    · intro t ht u hu he
      exact (hf t ht).symm.trans ((congrArg Nat.primeFactors he).trans (hf u hu))
    · intro n hn
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hn
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd t ht, s.prodPrimes_ne_zero⟩,
        (mem_filter.mp ht).2⟩
    · intro t ht
      rw [BoundingSieve.selbergTerms_apply, ← BoundingSieve.prod_primeFactors_nu (hd t ht),
        hf t ht, ← prod_mul_distrib]
      exact le_rfl
    · intro n hn _
      exact (s.selbergTerms_pos (Nat.mem_divisors.mp (mem_filter.mp hn).1).1).le
  rw [mul_comm 2, mul_assoc]
  exact (product_lower ha ha0 Y).trans (mul_le_mul_of_nonneg_left
    ((truncated_product ha hY).trans (mul_le_mul_of_nonneg_left hle (by norm_num)))
      (Nat.cast_nonneg _))

private lemma sifted_bound {a : ℤ} (ha : Even a) {Y ℓ : ℕ} (N : ℕ) (hY : 1 < Y)
    (hℓ : ℓ.Prime) (hYℓ : Y < ℓ) :
    (sieve a ha N ℓ Y).siftedSum ≤ (N : ℝ) / ℓ / levelSum (sieve a ha N ℓ Y) (Y ^ 32) +
      (Y : ℝ) ^ 384 := by
  let s := sieve a ha N ℓ Y
  have hR : 1 ≤ Y ^ 32 := Nat.one_le_pow _ _ (by omega)
  have hν (d : ℕ) (hd : d ∣ s.prodPrimes) : 1 ≤ (d : ℝ) * s.nu d := by
    let : NeZero d := ⟨ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd⟩
    have hpos : 1 ≤ (roots a d).card := card_pos.mpr ⟨0, by simp [roots]⟩
    change 1 ≤ (d : ℝ) * density a d
    rw [density_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))]
    exact_mod_cast hpos
  have h := levelWeights_errSum_le s _ hR hν (fun d hd => remainder_bound ha hℓ hYℓ hd)
  rw [Nat.cast_pow, ← pow_mul] at h
  exact (siftedSum_le_totalMass_div_levelSum_add_errSum s _ hR).trans (add_le_add le_rfl h)

/-- Separate the primes at most `Y`, which may themselves be removed by sifting. -/
private lemma count_le {a : ℤ} (ha : Even a) {N ℓ Y : ℕ} (T : Finset ℕ)
    (hT : ∀ n ∈ T, n ∈ progression a N ℓ ∧ n.Prime ∧
      ∀ q ∈ Y.primesLE, ¬ (q : ℤ) ∣ (n : ℤ) + a) :
    (T.card : ℝ) ≤ Y + (sieve a ha N ℓ Y).siftedSum := by
  let s := sieve a ha N ℓ Y
  have hs : T ⊆ Icc 1 Y ∪ (progression a N ℓ).filter (fun n =>
      s.prodPrimes.Coprime (value a n)) := by
    intro n hn
    obtain ⟨hn', hpr, hshift⟩ := hT n hn
    by_cases hy : n ≤ Y
    · exact mem_union_left _ (mem_Icc.mpr ⟨hpr.pos, hy⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨hn', ?_⟩)
    change (∏ p ∈ Y.primesLE, p).Coprime _
    refine Nat.coprime_prod_left_iff.mpr fun q hq => ?_
    obtain ⟨hqY, hqp⟩ := Nat.mem_primesLE.mp hq
    rw [hqp.coprime_iff_not_dvd, value, Int.natAbs_mul, Int.natAbs_natCast, hqp.dvd_mul]
    exact not_or.mpr ⟨fun hd => hy ((Nat.prime_dvd_prime_iff_eq hqp hpr).mp hd ▸ hqY),
      fun hd => hshift q hq (Int.natCast_dvd.mpr hd)⟩
  rw [BoundingSieve.siftedSum, sieve_count]
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact_mod_cast hc

private lemma estimate {x : ℝ} (hx : 1 < x) (hlog : log x ≤ x ^ ((1 : ℝ) / 8))
    {a : ℤ} (ha : Even a) (ha0 : a ≠ 0) {ℓ Y : ℕ} (hℓ : ℓ.Prime)
    (hℓx : (ℓ : ℝ) ≤ x ^ ((1 : ℝ) / 2)) (hY : 1 < Y) (hYℓ : Y < ℓ)
    (hYx : (Y : ℝ) ≤ x ^ ((1 : ℝ) / 1536)) (hxY : x ^ ((1 : ℝ) / 1536) < Y + 1) :
    (Y : ℝ) + (sieve a ha (⌊x⌋₊ + 1) ℓ Y).siftedSum ≤
      (2 + 4 * 1536 ^ 2 * (a.natAbs : ℝ)) * x / ((ℓ : ℝ) * log x ^ 2) := by
  let N := ⌊x⌋₊ + 1
  let G := levelSum (sieve a ha N ℓ Y) (Y ^ 32)
  have hG : 0 < G := zero_lt_one.trans_le (levelSum_ge_one _ _ (Nat.one_le_pow _ _ (by omega)))
  have hx0 : 0 < x := by linarith
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have hl := log_pos hx
  have hN : (N : ℝ) ≤ 2 * x := by
    unfold N
    push_cast
    linarith [Nat.floor_le hx0.le]
  have hg : log x ^ 2 ≤ 1536 ^ 2 * (2 * a.natAbs * G) := by
    have h := log_le_log (by positivity) hxY.le
    rw [log_rpow hx0] at h
    have ht : log x ≤ 1536 * log ((Y : ℝ) + 1) := by linarith
    refine (pow_le_pow_left₀ hl.le ht 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (level_lower ha ha0 N ℓ hY) (by norm_num)
  have hmain : (N : ℝ) / ℓ / G ≤ 4 * 1536 ^ 2 * (a.natAbs : ℝ) * x / (ℓ * log x ^ 2) := by
    field_simp
    linarith only [mul_le_mul hN hg (sq_nonneg _) (by positivity : 0 ≤ 2 * x)]
  have herr : (Y : ℝ) ^ 384 ≤ x / (ℓ * log x ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (x ^ ((1 : ℝ) / 1536)) ^ 384 * (x ^ ((1 : ℝ) / 2) * (x ^ ((1 : ℝ) / 8)) ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hYx _) (mul_le_mul hℓx
          (pow_le_pow_left₀ hl.le hlog _) (sq_nonneg _) (by positivity)) (by positivity)
            (by positivity)
      _ = x := by
        rw [← rpow_mul_natCast hx0.le, ← rpow_mul_natCast hx0.le, ← rpow_add hx0,
          ← rpow_add hx0]
        norm_num
  have hsmall : (Y : ℝ) ≤ (Y : ℝ) ^ 384 :=
    le_self_pow₀ (by exact_mod_cast hY.le) (by decide)
  have hb : (sieve a ha N ℓ Y).siftedSum ≤ (N : ℝ) / ℓ / G + (Y : ℝ) ^ 384 :=
    sifted_bound ha N hY hℓ hYℓ
  rw [add_mul, add_div, mul_div_assoc]
  change (Y : ℝ) + (sieve a ha N ℓ Y).siftedSum ≤ _
  linarith only [hsmall, herr, hb, hmain]

end
end calzado_shifted_primes_sifted_multiple_le

open calzado_shifted_primes_sifted_multiple_le in
open Classical in
/-- **Upper bound for sifted shifted primes divisible by a large prime.** Let $a$ be a nonzero
even integer. For real $x$ and a prime $\ell$ let $S_\ell(x)$ be the number of primes $n \le x$
such that $\ell$ divides $n + a$ and no prime $q < x^{1/5}$ divides $n + a$. There is a constant
$C$ such that for all sufficiently large $x$ and every prime $\ell$ with
$x^{1/5} < \ell \le x^{1/2}$, $S_\ell(x) \le C x / (\varphi(\ell) (\log x)^2)$, where $\varphi$ is
Euler's totient function.

Source: Angel Calzado, *A Bombieri-Vinogradov Result to Address the Parity
Problem*, INTEGERS 26 (2026), Article A117, Lemma 4
(`integers-2026-A117-lem-4`). -/
public theorem calzado_shifted_primes_sifted_multiple_le (a : ℤ) (ha : Even a)
    (ha0 : a ≠ 0) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ ℓ : ℕ, ℓ.Prime →
      x ^ ((1 : ℝ) / 5) < (ℓ : ℝ) → (ℓ : ℝ) ≤ x ^ ((1 : ℝ) / 2) →
      (((Finset.range (⌊x⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧ (ℓ : ℤ) ∣ (n : ℤ) + a ∧
          ∀ q : ℕ, q.Prime → (q : ℝ) < x ^ ((1 : ℝ) / 5) → ¬ (q : ℤ) ∣ (n : ℤ) + a)).card : ℝ)
        ≤ C * x / ((Nat.totient ℓ : ℝ) * Real.log x ^ 2) := by
  refine ⟨2 + 4 * 1536 ^ 2 * (a.natAbs : ℝ), ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1536)).eventually (eventually_ge_atTop 2),
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).def zero_lt_one]
      with x hx hx2 hlog
  intro ℓ hℓ hlo hhi
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  simp only [Real.norm_eq_abs, abs_of_pos hl, abs_of_pos (rpow_pos_of_pos hx0 _), one_mul] at hlog
  let Y := ⌊x ^ ((1 : ℝ) / 1536)⌋₊
  have hY : 1 < Y := Nat.le_floor (by norm_num; exact hx2)
  have hYx : (Y : ℝ) ≤ x ^ ((1 : ℝ) / 1536) := Nat.floor_le (by positivity)
  have hlow := hYx.trans_lt (rpow_lt_rpow_of_exponent_lt hx (by norm_num :
    (1 : ℝ) / 1536 < 1 / 5))
  have hYℓ : Y < ℓ := by exact_mod_cast hlow.trans hlo
  refine le_trans ?_ ((estimate hx hlog ha ha0 hℓ hhi hY hYℓ hYx (Nat.lt_floor_add_one _)).trans ?_)
  · apply count_le ha
    intro n hn
    obtain ⟨hn, hpr, hd, hq⟩ := mem_filter.mp hn
    refine ⟨mem_filter.mpr ⟨hn, hd⟩, hpr, fun q h => ?_⟩
    obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp h
    exact hq q hp ((Nat.cast_le.mpr hle).trans_lt hlow)
  · have ht := Nat.totient_pos.mpr hℓ.pos
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le ℓ)) (sq_nonneg _))

end MetaMathlibExt
