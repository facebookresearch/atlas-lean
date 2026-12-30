/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import MathlibExt.Analysis.SpecialFunctions.Exp.Zelinsky
public import MathlibExt.Analysis.SpecialFunctions.Log.Zelinsky
public import MathlibExt.NumberTheory.ArithmeticFunction.AbundancySupDivIndex
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeProduct
public import MathlibExt.NumberTheory.EulerPrime
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectAbundancySurplus
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSum
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumNotIsEulerPrimeOfMod165Eq
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumPrimitiveNondeficientPrimeReciprocalSumGe
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumOddPerfectPrimeReciprocalSumLeOfGcdFifteen
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumPrimitiveNondeficientPrimeReciprocalSumLtOfSingleOddExponent
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumOddPerfectPrimeReciprocalSumLtLogTwoSub
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Prime products of odd perfect numbers

`oddPerfect_abundancySup_le_of_gcd_fifteen` uses the reciprocal sum to control the
product over large primes. For small primes we bound the contribution of each prime
power separately.
-/

open MathlibExt.NumberTheory.PrimitiveNondeficientWanted

namespace MetaMathlibExt

@[expose] public section

section Helpers

-- Discount each prime-power ratio by a share of the reciprocal sum.
private def weight (D p k : ℕ) : ℚ :=
  (1 - 1 / (p : ℚ) / D) * ((p : ℚ) ^ (k + 1) / ((p : ℚ) ^ (k + 1) - 1))

-- A list entry (p, k) supplies a lower bound k on the exponent if p occurs.
-- The maximum allows the prime to be absent.
private def bound (D : ℕ) (B : ℚ) : List (ℕ × ℕ) → ℚ
  | [] => B
  | (p, k) :: l => max 1 (weight D p k) * bound D B l

-- Beyond the cutoff L the weight is at most one, except possibly at the Euler prime.
private def Covers (L q : ℕ) (B : ℚ) (p k : ℕ) : List (ℕ × ℕ) → Prop
  | [] => (L ≤ p ∧ 2 ≤ k) ∨ (p = q ∧ 17 ≤ p ∧ 289 / 288 ≤ B)
  | (a, e) :: l => (p = a ∧ e ≤ k) ∨ Covers L q B p k l

private lemma ratio_le {p k : ℕ} {x : ℚ} (hx : 1 < x)
    (hle : x ≤ (p : ℚ) ^ (k + 1)) :
    (p : ℚ) ^ (k + 1) / ((p : ℚ) ^ (k + 1) - 1) ≤ x / (x - 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private lemma weights_le (L q : ℕ) (hL : 1 ≤ L) (B : ℚ) (hB : 1 ≤ B)
    (e : ℕ → ℕ) (l : List (ℕ × ℕ)) (s : Finset ℕ)
    (hs : ∀ p ∈ s, 1 < p ∧ 1 ≤ e p ∧ Covers L q B p (e p) l) :
    ∏ p ∈ s, weight (L ^ 2) p (e p) ≤ bound (L ^ 2) B l := by
  have hpos (p : ℕ) (hp : 1 < p) : 0 ≤ 1 - 1 / (p : ℚ) / ↑(L ^ 2 : ℕ) := by
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp
    have hL' : (1 : ℚ) ≤ ↑(L ^ 2 : ℕ) := by
      rw [Nat.cast_pow]
      exact one_le_pow₀ (by exact_mod_cast hL)
    rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul, one_div]
    exact (inv_le_one_of_one_le₀ hp'.le).trans hL'
  have hw (p : ℕ) (hp : 1 < p) : 0 ≤ weight (L ^ 2) p (e p) := by
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp
    exact mul_nonneg (hpos p hp) (div_nonneg (by positivity)
      (sub_nonneg.mpr (one_le_pow₀ hp'.le)))
  induction l generalizing s with
  | nil =>
    have htail (p : ℕ) (hp : p ∈ s) :
        weight (L ^ 2) p (e p) ≤ if p = q then B else 1 := by
      obtain ⟨hp, he, hc⟩ := hs p hp
      have hp' : (1 : ℚ) < p := by exact_mod_cast hp
      have ht : 1 < (p : ℚ) ^ (e p + 1) := one_lt_pow₀ hp' (by omega)
      rcases hc with ⟨hl, hk⟩ | ⟨rfl, h17, hb⟩
      · apply le_trans _ (show (1 : ℚ) ≤ if p = q then B else 1 by split <;> first | exact hB | rfl)
        have hu : (p : ℚ) * ↑(L ^ 2 : ℕ) ≤ (p : ℚ) ^ (e p + 1) := by
          rw [pow_succ' (p : ℚ), Nat.cast_pow]
          exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity)
            (show (L : ℚ) ≤ p by exact_mod_cast hl) 2).trans
              (pow_le_pow_right₀ hp'.le hk)) (by positivity)
        rw [weight, ← mul_div_assoc, div_le_iff₀ (sub_pos.mpr ht),
          one_mul]
        have hD : (0 : ℚ) < ↑(L ^ 2 : ℕ) := by positivity
        field_simp
        linarith
      · rw [ite_eq_left rfl, weight]
        have hu : (289 : ℚ) ≤ (p : ℚ) ^ (e p + 1) := by
          calc
            _ = (17 : ℚ) ^ 2 := by norm_num
            _ ≤ (p : ℚ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h17) _
            _ ≤ _ := pow_le_pow_right₀ hp'.le (by omega)
        exact (mul_le_of_le_one_left (div_nonneg (by positivity) (by linarith))
          (sub_le_self _ (by positivity))).trans
          ((ratio_le (by norm_num) hu).trans (by norm_num at hb ⊢; exact hb))
    rw [bound]
    refine (Finset.prod_le_prod₀ (fun p hp => hw p (hs p hp).1) htail).trans ?_
    by_cases hq : q ∈ s <;> simp [Finset.prod_ite_eq', hq, hB]
  | cons a l ih =>
    obtain ⟨a, k⟩ := a
    rw [bound]
    by_cases ha : a ∈ s ∧ k ≤ e a
    · rw [← Finset.mul_prod_erase _ _ ha.1]
      have hp : (1 : ℚ) < a := by exact_mod_cast (hs a ha.1).1
      refine mul_le_mul (le_max_of_le_right ?_) (ih (s.erase a) ?_)
        (Finset.prod_nonneg fun p h => hw p (hs p (Finset.mem_of_mem_erase h)).1)
        (le_trans zero_le_one (le_max_left _ _))
      · exact mul_le_mul_of_nonneg_left (ratio_le (one_lt_pow₀ hp (by omega))
          (pow_le_pow_right₀ hp.le (Nat.succ_le_succ ha.2))) (hpos a (hs a ha.1).1)
      · intro p h
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp h
        obtain ⟨hp, he, hc⟩ := hs p hm
        exact ⟨hp, he, Or.resolve_left hc fun h => hne h.1⟩
    · refine (le_mul_of_one_le_left (Finset.prod_nonneg fun p h => hw p (hs p h).1)
        (le_max_left 1 (weight (L ^ 2) a k))).trans ?_
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (le_max_left _ _))
      apply ih
      intro p h
      obtain ⟨hp, he, hc⟩ := hs p h
      refine ⟨hp, he, Or.resolve_left hc ?_⟩
      rintro ⟨rfl, hk⟩
      exact ha ⟨h, hk⟩

private lemma discount_le (s : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ p ∈ s, 0 ≤ f p ∧ f p ≤ 1) :
    1 - ∑ p ∈ s, f p ≤ ∏ p ∈ s, (1 - f p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    have ha := hf p (Finset.mem_insert_self p s)
    have hb := fun a (h : a ∈ s) => hf a (Finset.mem_insert_of_mem h)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hb) (sub_nonneg.mpr ha.2))
    linarith [mul_nonneg ha.1 (Finset.sum_nonneg fun a h => (hb a h).1)]

-- Multiplying the discounts costs at most the sum of the reciprocal primes divided by L².
private lemma product_estimate {n : ℕ} (hperf : n.Perfect) (L q : ℕ) (B : ℚ)
    (l : List (ℕ × ℕ)) (t C : ℚ)
    (ht : ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ (t : ℝ))
    (hL : 1 ≤ L) (hB : 1 ≤ B) (hd : 0 < 1 - t / ↑(L ^ 2 : ℕ))
    (hc : 2 * bound (L ^ 2) B l ≤ C * (1 - t / ↑(L ^ 2 : ℕ)))
    (h : ∀ p ∈ n.primeFactors, Covers L q B p (n.factorization p) l) :
    abundancySup n ≤ C := by
  have hn := hperf.2.ne'
  have ht' : ∑ p ∈ n.primeFactors, (1 : ℚ) / p ≤ t := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using ht
  have hD : (1 : ℚ) ≤ ↑(L ^ 2 : ℕ) := by
    rw [Nat.cast_pow]
    exact one_le_pow₀ (by exact_mod_cast hL)
  have hw := weights_le L q hL B hB n.factorization l n.primeFactors fun p hp =>
    ⟨(Nat.prime_of_mem_primeFactors hp).one_lt,
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hp), h p hp⟩
  simp only [weight, Finset.prod_mul_distrib] at hw
  have hindex : abundancyIndex n = 2 := by
    rw [abundancyIndex, (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf,
      Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by exact_mod_cast hn)]
  have hr : abundancySup n / 2 = ∏ p ∈ n.primeFactors,
      (p : ℚ) ^ (n.factorization p + 1) / ((p : ℚ) ^ (n.factorization p + 1) - 1) := by
    have he : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
    rw [← hindex, abundancyIndex, abundancySup, ← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn, he]
    simp only [mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p _ => by rw [div_div_div_eq, mul_geom_sum, ← pow_succ']
  rw [← hr] at hw
  have hu := discount_le n.primeFactors (fun p => (1 : ℚ) / p / ↑(L ^ 2 : ℕ)) (by
    intro p hp
    have hp' : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity), one_mul, one_div]
    exact (inv_le_one_of_one_le₀ hp'.le).trans hD)
  have hdiv := div_le_div_of_nonneg_right ht' (show (0 : ℚ) ≤ ↑(L ^ 2 : ℕ) by positivity)
  rw [div_eq_mul_inv, Finset.sum_mul] at hdiv
  simp only [← div_eq_mul_inv] at hdiv
  have ha : 0 ≤ abundancySup n / 2 := by
    apply div_nonneg _ (by norm_num)
    exact Finset.prod_nonneg fun p hp => div_nonneg (by positivity)
      (sub_nonneg.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
  have hv := mul_le_mul_of_nonneg_right
    ((sub_le_sub_left hdiv 1).trans hu) ha
  apply le_of_mul_le_mul_right _ hd
  linarith only [hv, hw, hc]

private lemma sigma_dvd {n p k : ℕ} (hperf : n.Perfect) (hp : p ∈ n.primeFactors)
    (hk : n.factorization p = k) : (∑ i ∈ Finset.range (k + 1), p ^ i) ∣ 2 * n := by
  rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf,
    ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hperf.2.ne']
  simp only [mul_one, ← hk]
  exact Finset.dvd_prod_of_mem _ hp

private lemma exponent_cases {n q a m : ℕ} (h : EulerianForm n q a m)
    {p : ℕ} (hp : p ∈ n.primeFactors) :
    (n.factorization p = 1 ∧ p = q ∧ p % 4 = 1) ∨ n.factorization p = 2 ∨
      4 ≤ n.factorization p := by
  obtain ⟨hperf, _, hq, hn, hq4, ha4, hcop⟩ := h
  have he := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    hperf.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  rw [hn, Nat.factorization_mul_apply_of_coprime (hcop.pow a 2)] at he ⊢
  by_cases hpq : p = q
  · subst p
    have hm := Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hcop)
    rw [Nat.factorization_pow_self hq, Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul, hm, mul_zero, add_zero]
    change a % 4 = 1 at ha4
    change q % 4 = 1 at hq4
    rcases (show a = 1 ∨ 4 ≤ a by omega) with ha | ha
    · exact Or.inl ⟨ha, trivial, hq4⟩
    · exact Or.inr (Or.inr ha)
  · simp [Nat.factorization_pow, hq.factorization, hpq] at he ⊢
    omega

private lemma small_prime {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨
      p = 29 ∨ p = 31 ∨ 37 ≤ p := by
  have hb : ∀ i : Fin 37, Nat.Prime i.val → i.val ≠ 2 →
      i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨
        i.val = 19 ∨ i.val = 23 ∨ i.val = 29 ∨ i.val = 31 := by decide
  by_cases h : p < 37
  · have ha := hb ⟨p, h⟩ (Nat.prime_of_mem_primeFactors hp) (by
      change p ≠ 2
      rintro rfl
      exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    simp only at ha
    tauto
  · omega

-- A square at 7, 19 or 31 would force a factor of three in the divisor sum.
private lemma no_three {n q a m p : ℕ} (h : EulerianForm n q a m)
    (h3 : ¬3 ∣ n) (hp : p ∈ n.primeFactors) :
    p ≠ 3 ∧ (p = 5 → 2 ≤ n.factorization p) ∧
    (p = 7 ∨ p = 19 ∨ p = 31 → 4 ≤ n.factorization p) := by
  have hd (k : ℕ) (hk : n.factorization p = k)
      (hdvd : 3 ∣ ∑ i ∈ Finset.range (k + 1), p ^ i) : False :=
    h3 ((Nat.prime_three.dvd_mul.mp (hdvd.trans (sigma_dvd h.1 hp hk))).resolve_left
      (by decide))
  have he := exponent_cases h hp
  refine ⟨fun h' => h3 (h' ▸ Nat.dvd_of_mem_primeFactors hp), ?_, ?_⟩
  · rintro rfl
    by_contra hb
    exact hd 1 (by omega) (by decide)
  · intro hx
    by_contra hb
    apply hd 2 (by omega)
    rcases hx with rfl | rfl | rfl <;> decide

private lemma cover_five {n p L q k : ℕ} {B : ℚ} {l r : List (ℕ × ℕ)}
    (hl : l = [(5, 2)] ∨ (l = [] ∧ ¬5 ∣ n)) (hp : p ∈ n.primeFactors)
    (h5 : p = 5 → 2 ≤ k) (hr : p ≠ 5 → Covers L q B p k r) :
    Covers L q B p k (l ++ r) := by
  rcases hl with rfl | ⟨rfl, hn⟩
  · by_cases he : p = 5
    · exact Or.inl ⟨he, h5 he⟩
    · exact Or.inr (hr he)
  · exact hr (fun he => hn (he ▸ Nat.dvd_of_mem_primeFactors hp))

-- If the Euler prime is small, the tighter cutoff accounts for primes up to 31.
private lemma without_three {n q a m : ℕ} (h : EulerianForm n q a m)
    (h3 : ¬3 ∣ n) (t C : ℚ) (ht : ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ (t : ℝ))
    (l : List (ℕ × ℕ)) (hl : l = [(5, 2)] ∨ (l = [] ∧ ¬5 ∣ n))
    (hd : t < 1)
    (h17 : 2 * bound (17 ^ 2) (289 / 288) (l ++ [(7, 4), (11, 2), (13, 2)]) ≤
      C * (1 - t / 289))
    (h37 : 2 * bound (37 ^ 2) 1 (l ++ [(7, 4), (11, 2), (13, 1), (17, 2),
      (19, 4), (23, 2), (29, 2), (31, 4)]) ≤ C * (1 - t / 1369)) :
    abundancySup n ≤ C := by
  by_cases hq : 17 ≤ q
  · refine product_estimate h.1 17 q (289 / 288) (l ++ [(7, 4), (11, 2), (13, 2)])
      t C ht (by decide) (by norm_num) (by norm_num; linarith)
      (by norm_num; norm_num at h17; exact h17) ?_
    intro p hp
    have hs := small_prime h.2.1 hp
    have he := exponent_cases h hp
    obtain ⟨hne, h5, h7⟩ := no_three h h3 hp
    apply cover_five hl hp h5
    intro hp5
    norm_num [Covers]
    omega
  · refine product_estimate h.1 37 q 1 (l ++ [(7, 4), (11, 2), (13, 1), (17, 2),
      (19, 4), (23, 2), (29, 2), (31, 4)]) t C ht (by decide) le_rfl
      (by norm_num; linarith) (by norm_num; norm_num at h37; exact h37) ?_
    intro p hp
    have hs := small_prime h.2.1 hp
    have he := exponent_cases h hp
    obtain ⟨hne, h5, h7⟩ := no_three h h3 hp
    apply cover_five hl hp h5
    intro hp5
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hlarge
    · contradiction
    · contradiction
    all_goals
      norm_num [Covers] at he h7 ⊢
      omega

private lemma subsum_le {n : ℕ} (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
    ∑ p ∈ s, (1 : ℝ) / p ≤ ∑ p ∈ n.primeFactors, (1 : ℝ) / p :=
  Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity

private lemma mem_of_exp {n p : ℕ} (hn : n.Perfect) (hp : p.Prime)
    (he : n.factorization p ≠ 0) : p ∈ n.primeFactors := by
  exact Nat.mem_primeFactors.mpr ⟨hp, by
    by_contra hd
    exact he (Nat.factorization_eq_zero_of_not_dvd hd), hn.2.ne'⟩

-- When 13 occurs once and 7 twice, the forced factor 19 leaves no room for 11.
private lemma with_three {n q a m : ℕ} (h : EulerianForm n q a m)
    (h3 : 3 ∈ n.primeFactors) (h5 : ¬5 ∣ n)
    (ht : ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ 0.657304) :
    abundancySup n ≤ 2.096234 := by
  have ht' : ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ ((0.657304 : ℚ) : ℝ) := by
    norm_num at ht ⊢
    exact ht
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) :
      p = 3 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ 17 ≤ p := by
    have hp5 : p ≠ 5 := fun h' => h5 (h' ▸ Nat.dvd_of_mem_primeFactors hp)
    have := small_prime h.2.1 hp
    omega
  by_cases he : n.factorization 13 = 1
  · have h13 := mem_of_exp h.1 (by decide : Nat.Prime 13) (by omega)
    have hq : q = 13 := by have := exponent_cases h h13; omega
    by_cases hk : n.factorization 7 = 2
    · have h7 := mem_of_exp h.1 (by decide : Nat.Prime 7) (by omega)
      have h19 : 19 ∈ n.primeFactors := by
        have hd : 19 ∣ 2 * n :=
          dvd_trans (by decide : 19 ∣ ∑ i ∈ Finset.range (2 + 1), 7 ^ i) (sigma_dvd h.1 h7 hk)
        exact Nat.mem_primeFactors.mpr ⟨by decide,
          ((show Nat.Prime 19 by decide).dvd_mul.mp hd).resolve_left (by decide), h.1.2.ne'⟩
      have h11 : 11 ∉ n.primeFactors := by
        intro hm
        have hu := (subsum_le {3, 7, 11, 13, 19} (n := n)
          (by simp [Finset.insert_subset_iff, h3, h7, hm, h13, h19])).trans ht
        norm_num at hu
      refine product_estimate h.1 17 q 1 [(3, 2), (7, 2), (13, 1)] 0.657304 _
        ht' (by decide) le_rfl (by norm_num) (by decide +kernel) ?_
      intro p hp
      have hp11 : p ≠ 11 := by rintro rfl; contradiction
      have := hs p hp
      have he' := exponent_cases h hp
      norm_num [Covers]
      omega
    · refine product_estimate h.1 17 q 1 [(3, 2), (7, 4), (11, 2), (13, 1)] 0.657304 _
        ht' (by decide) le_rfl (by norm_num) (by decide +kernel) ?_
      intro p hp
      have hp7 : p = 7 → n.factorization p ≠ 2 := by rintro rfl; exact hk
      have := hs p hp
      have he' := exponent_cases h hp
      norm_num [Covers]
      omega
  · refine product_estimate h.1 17 q (289 / 288) [(3, 2), (7, 2), (11, 2), (13, 2)]
      0.657304 _ ht' (by decide) (by norm_num) (by norm_num) (by decide +kernel) ?_
    intro p hp
    have hp13 : p = 13 → n.factorization p ≠ 1 := by rintro rfl; exact he
    have := hs p hp
    have he' := exponent_cases h hp
    norm_num [Covers]
    omega

-- If 3 occurs twice, its divisor sum forces 13, excluding both 7 and 11.
private lemma with_fifteen {n q a m : ℕ} (h : EulerianForm n q a m)
    (h3 : 3 ∈ n.primeFactors) (h5 : 5 ∈ n.primeFactors)
    (ht : ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ 0.673770) :
    abundancySup n ≤ 2.165439 := by
  have ht' : ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ ((0.673770 : ℚ) : ℝ) := by
    norm_num at ht ⊢
    exact ht
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) :
      p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ 17 ≤ p := by
    have := small_prime h.2.1 hp
    omega
  by_cases he : n.factorization 5 = 1
  · have hq : q = 5 := by have := exponent_cases h h5; omega
    by_cases hk : n.factorization 3 = 2
    · have h13 : 13 ∈ n.primeFactors := by
        have hd : 13 ∣ 2 * n :=
          dvd_trans (by decide : 13 ∣ ∑ i ∈ Finset.range (2 + 1), 3 ^ i) (sigma_dvd h.1 h3 hk)
        exact Nat.mem_primeFactors.mpr ⟨by decide,
          ((show Nat.Prime 13 by decide).dvd_mul.mp hd).resolve_left (by decide), h.1.2.ne'⟩
      refine product_estimate h.1 17 q 1 [(3, 2), (5, 1), (13, 2)] 0.673770 _
        ht' (by decide) le_rfl (by norm_num) (by decide +kernel) ?_
      intro p hp
      have hsmall : ¬(p = 7 ∨ p = 11) := by
        intro hh
        have hu := (subsum_le {3, 5, p, 13} (n := n)
          (by simp [Finset.insert_subset_iff, h3, h5, hp, h13])).trans ht
        rcases hh with rfl | rfl <;> norm_num at hu
      have := hs p hp
      have he' := exponent_cases h hp
      norm_num [Covers]
      omega
    · refine product_estimate h.1 17 q 1 [(3, 4), (5, 1), (7, 2), (11, 2), (13, 2)]
        0.673770 _ ht' (by decide) le_rfl (by norm_num) (by decide +kernel) ?_
      intro p hp
      have hp3 : p = 3 → n.factorization p ≠ 2 := by rintro rfl; exact hk
      have := hs p hp
      have he' := exponent_cases h hp
      norm_num [Covers]
      omega
  · refine product_estimate h.1 17 q (289 / 288) [(3, 2), (5, 2), (7, 2), (11, 2), (13, 1)]
      0.673770 _ ht' (by decide) (by norm_num) (by norm_num) (by decide +kernel) ?_
    intro p hp
    have hp5 : p = 5 → n.factorization p ≠ 1 := by rintro rfl; exact he
    have := hs p hp
    have he' := exponent_cases h hp
    norm_num [Covers]
    omega

end Helpers

/-- **Suryanarayana's bounds on the prime product of an odd perfect number.** Let $n$ be an odd
perfect number and $H(n) = \prod_{p \mid n} p/(p-1)$, the product over the primes $p$ dividing $n$.
If $\gcd(15, n) = 1$ then $H(n) \le 2.014754$; if $\gcd(15, n) = 3$ then $H(n) \le 2.096234$;
if $\gcd(15, n) = 5$ then $H(n) \le 2.031002$; and if $\gcd(15, n) = 15$ then
$H(n) \le 2.165439$.

Source: Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd
Perfect or Odd Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59,
Proposition 2, Table 2 (`integers-2025-A59-prop-2`). -/
public theorem oddPerfect_abundancySup_le_of_gcd_fifteen
    (n : ℕ) (hodd : Odd n) (hperf : n.Perfect) :
    (Nat.gcd 15 n = 1 → abundancySup n ≤ 2.014754) ∧
      (Nat.gcd 15 n = 3 → abundancySup n ≤ 2.096234) ∧
      (Nat.gcd 15 n = 5 → abundancySup n ≤ 2.031002) ∧
      (Nat.gcd 15 n = 15 → abundancySup n ≤ 2.165439)
    := by
  obtain ⟨q, a, m, hq, hn, hq4, ha4, hcop⟩ := euler_odd_perfect_form n hodd hperf
  have h : EulerianForm n q a m := ⟨hperf, hodd, hq, hn, hq4, ha4, hcop⟩
  obtain ⟨ht1, ht3, ht5, ht15⟩ := oddPerfect_primeReciprocalSum_le_of_gcd_fifteen n hodd hperf
  have h3 : 3 ∣ Nat.gcd 15 n ↔ 3 ∣ n :=
    ⟨fun hd => hd.trans (Nat.gcd_dvd_right _ _), Nat.dvd_gcd (by decide)⟩
  have h5 : 5 ∣ Nat.gcd 15 n ↔ 5 ∣ n :=
    ⟨fun hd => hd.trans (Nat.gcd_dvd_right _ _), Nat.dvd_gcd (by decide)⟩
  refine ⟨fun hg => ?_, fun hg => ?_, fun hg => ?_, fun hg => ?_⟩
  · specialize ht1 hg
    rw [hg] at h3 h5
    refine without_three h (mt h3.mpr (by decide)) 0.693148 _ ?_ []
      (.inr ⟨rfl, mt h5.mpr (by decide)⟩) (by norm_num) (by decide +kernel)
      (by decide +kernel)
    norm_num at ht1 ⊢
    exact ht1
  · specialize ht3 hg
    rw [hg] at h3 h5
    exact with_three h (Nat.mem_primeFactors.mpr ⟨by decide, h3.mp (by decide), hperf.2.ne'⟩)
      (mt h5.mpr (by decide)) ht3
  · specialize ht5 hg
    rw [hg] at h3
    refine without_three h (mt h3.mpr (by decide)) 0.678036 _ ?_ [(5, 2)]
      (.inl rfl) (by norm_num) (by decide +kernel) (by decide +kernel)
    norm_num at ht5 ⊢
    exact ht5
  · specialize ht15 hg
    rw [hg] at h3 h5
    exact with_fifteen h
      (Nat.mem_primeFactors.mpr ⟨by decide, h3.mp (by decide), hperf.2.ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨by decide, h5.mp (by decide), hperf.2.ne'⟩) ht15

end

end MetaMathlibExt
