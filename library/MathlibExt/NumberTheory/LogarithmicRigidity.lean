/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.InversePairCount
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace MathlibExt.NumberTheory.AdditiveFunctionBoundedDifferences

open Finset Real

private theorem prime_sum (D : ℕ) (hD : 0 < D) :
    log D - 1 ≤ 2 * ∑ d ∈ D.factorial.primeFactors, log d / d := by
  have h := Real.le_sum_log_nat D
  rw [Real.sum_log_eq_log_factorial, Real.log_nat_eq_sum_factorization D.factorial, Finsupp.sum,
    Nat.support_factorization] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < D)
  rw [mul_sub, mul_one, ← mul_assoc, mul_sum]
  refine h.trans (sum_le_sum fun d hd => ?_)
  have hp := (Nat.mem_primeFactors.mp hd).1
  have hd0 := hp.pos
  have hh : D.factorial.factorization d * d ≤ D * 2 := by
    have h₁ := (Nat.le_div_iff_mul_le (by have := hp.two_le; omega : 0 < d - 1)).mp
      (Nat.factorization_factorial_le_div_pred hp D)
    have := Nat.mul_le_mul_left (D.factorial.factorization d)
      (by have := hp.two_le; omega : d ≤ (d - 1) * 2)
    linarith
  have hh' : (D.factorial.factorization d : ℝ) * d ≤ D * (2 : ℝ) := by exact_mod_cast hh
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hh' (Real.log_natCast_nonneg d)]

private theorem prime_tail (D B : ℕ) (hD : 0 < D) (hB : 4 * (B : ℝ) + 2 ≤ log D) :
    ∃ S : Finset ℕ, (∀ d ∈ S, d.Prime ∧ B < d ∧ d ≤ D) ∧ log D / 4 ≤ ∑ d ∈ S, log d / d := by
  let s := D.factorial.primeFactors
  refine ⟨s.filter (B < ·), ?_, ?_⟩
  · intro d hd
    obtain ⟨hd, hbig⟩ := mem_filter.mp hd
    have hp := (Nat.mem_primeFactors.mp hd).1
    refine ⟨hp, hbig, le_of_not_gt fun hlt => ?_⟩
    have hne : D.factorial.factorization d ≠ 0 := Finsupp.mem_support_iff.mp
      (by rw [Nat.support_factorization]; exact hd)
    exact hne (Nat.factorization_factorial_eq_zero_of_lt hlt)
  · have hs : ∑ d ∈ s.filter (fun d => ¬ B < d), log d / d ≤ (B : ℝ) := by
      calc
        _ ≤ ∑ _d ∈ Icc 1 B, (1 : ℝ) := by
          apply sum_le_sum_of_injOn id (Set.injOn_id _)
          · rw [image_id]
            intro d hd
            obtain ⟨hd, h⟩ := mem_filter.mp hd
            exact mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp hd).1.pos, le_of_not_gt h⟩
          · intro d hd
            have hp := (Nat.mem_primeFactors.mp (mem_filter.mp hd).1).1.pos
            exact (div_le_one (by positivity)).mpr (Real.log_le_self (by positivity))
          · intros; norm_num
        _ = B := by simp
    have h := prime_sum D hD
    change _ ≤ 2 * ∑ d ∈ s, log d / d at h
    rw [← sum_filter_add_sum_filter_not s (B < ·)] at h
    linarith

private theorem close_powers (p q : ℕ) (hp : 1 < p) (hq : 1 < q) (R : ℝ) :
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ R ≤ log (p ^ k : ℕ) ∧ R ≤ log (q ^ l : ℕ) ∧
      |log ((p ^ k : ℕ) ^ 32 : ℕ) - log ((q ^ l : ℕ) ^ 32 : ℕ)| ≤ log (1.0001 : ℝ) := by
  have hp' := Real.log_pos (by exact_mod_cast hp : (1 : ℝ) < p)
  have hq' := Real.log_pos (by exact_mod_cast hq : (1 : ℝ) < q)
  have hc := Real.log_pos (by norm_num : (1 : ℝ) < 1.0001)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (0 : ℝ) (max (R / log p) (R / log q)))
  obtain ⟨hN₀, hNp, hNq⟩ := (max_lt_iff.mp hN).imp_right max_lt_iff.mp
  have hN' : 0 < N := by exact_mod_cast hN₀
  let ε := min (log p / log q) (log 1.0001 / (32 * N * log q))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨j, i, hi, -, hij⟩ := Real.exists_int_int_abs_mul_sub_le (log p / log q) (Nat.succ_pos n)
  have hlt : |(i : ℝ) * (log p / log q) - j| < ε :=
    lt_of_le_of_lt hij (lt_of_le_of_lt (by push_cast; gcongr; linarith) hn)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hlt
  have hj : 0 < (j : ℝ) := by
    have hii : (1 : ℝ) ≤ i := by exact_mod_cast hi
    linarith [(abs_lt.mp h₁).2, le_mul_of_one_le_left (div_pos hp' hq').le hii]
  have hj' : 0 < j := by exact_mod_cast hj
  refine ⟨N * i.toNat, N * j.toNat, Nat.mul_pos hN' (by omega), Nat.mul_pos hN' (by omega),
    ?_, ?_, ?_⟩
  · rw [Nat.cast_pow, log_pow, Nat.cast_mul]
    refine ((div_lt_iff₀ hp').mp hNp).le.trans ?_
    gcongr
    exact le_mul_of_one_le_right hN₀.le (by exact_mod_cast (show 1 ≤ i.toNat by omega))
  · rw [Nat.cast_pow, log_pow, Nat.cast_mul]
    refine ((div_lt_iff₀ hq').mp hNq).le.trans ?_
    gcongr
    exact le_mul_of_one_le_right hN₀.le (by exact_mod_cast (show 1 ≤ j.toNat by omega))
  · simp only [Nat.cast_pow, log_pow, Nat.cast_mul, Nat.cast_ofNat]
    rw [← Int.cast_natCast i.toNat, ← Int.cast_natCast j.toNat, Int.toNat_of_nonneg hi.le,
      Int.toNat_of_nonneg hj'.le]
    rw [lt_div_iff₀ (by positivity), ← abs_of_pos (show 0 < 32 * (N : ℝ) * log q by positivity),
      ← abs_mul] at h₂
    convert h₂.le using 2
    field_simp

private abbrev CompleteAdd (f : ℕ → ℝ) := ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b
private abbrev Bound (f : ℕ → ℝ) (C : ℝ) := ∀ n : ℕ, 0 < n → |f (n + 1) - f n| < C

private theorem complete_pow {f : ℕ → ℝ} (hf : CompleteAdd f) (p : ℕ) (hp : 0 < p) (k : ℕ) :
    f (p ^ k) = k * f p := by
  induction k with
  | zero =>
    have := hf 1 1 one_pos one_pos
    simp at this
    simp [this]
  | succ k ih => rw [pow_succ, hf _ _ (by positivity) hp, ih, Nat.cast_succ]; ring

private theorem totient_lower {m p k : ℕ} (hp : p.Prime) (hbig : 10000 ≤ p)
    (hk : 0 < k) (hm : m = (p ^ k) ^ 32) : 0.9999 * (m : ℝ) ≤ m.totient := by
  have h : 9999 * m ≤ 10000 * m.totient := by
    have he : m = p ^ (k * 32 - 1 + 1) := by rw [hm, ← pow_mul, Nat.sub_add_cancel (by omega)]
    rw [he, Nat.totient_prime_pow_succ hp, pow_succ]
    linarith [Nat.mul_le_mul_left (p ^ (k * 32 - 1)) (show 9999 * p ≤ 10000 * (p - 1) by omega)]
  have : 9999 * (m : ℝ) ≤ 10000 * m.totient := by exact_mod_cast h
  linarith

private theorem high_lower {F : ℕ → ℝ} {C : ℝ} (hf : CompleteAdd F)
    (hnn : ∀ a : ℕ, 0 < a → 0 ≤ F a) (hc : Bound F C)
    {p k m X Y : ℕ} (hp : p.Prime) (hp' : 10000 ≤ p) (hk : 0 < k) (hm : m = (p ^ k) ^ 32)
    (hpF : 0.9999 * log p ≤ F p) (hY : 0 < Y) (hym : Y ≤ m) (hmx : m ≤ X)
    (hxy : (X : ℝ) ≤ 1.0001 * Y) {S : Finset ℕ}
    (hS : ∀ d ∈ S, d.Prime ∧ 64 ≤ d ∧ p ≠ d ∧ d ≤ p ^ k) :
    Y * (0.999 * log Y + (∑ d ∈ S, F d / d) / 2) ≤
      2 * (∑ n ∈ Ico Y (2 * X), F n) + 2 * Y * C := by
  have hmul : 0.9999 * log m ≤ F m := by
    rw [hm, complete_pow hf _ (pow_pos hp.pos _) _, complete_pow hf _ hp.pos _]
    simp only [Nat.cast_pow, log_pow, Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left hpF (Nat.cast_nonneg (α := ℝ) k)]
  have h₁ : 0.9999 * log Y ≤ F m := by
    have : log Y ≤ log m := log_le_log (by positivity) (by exact_mod_cast hym)
    linarith
  have h₂ := totient_lower hp hp' hk hm
  have hym' : (Y : ℝ) ≤ m := by exact_mod_cast hym
  have hm' := hY.trans_le hym
  have hlog := Real.log_natCast_nonneg Y
  have hmain : 0.999 * Y * log Y ≤ m.totient * F m := by
    calc
      _ ≤ (0.9999 * Y) * (0.9999 * log Y) := by linarith [mul_nonneg (Nat.cast_nonneg Y) hlog]
      _ ≤ _ := mul_le_mul (by linarith) h₁ (by positivity) (by positivity)
  have htail : 0 ≤ ∑ d ∈ S, F d / d := sum_nonneg fun d hd =>
    div_nonneg (hnn _ (hS _ hd).1.pos) (by positivity)
  have hsum : ∑ n ∈ Ico m (2 * m), F n ≤ ∑ n ∈ Ico Y (2 * X), F n := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [mem_Ico] at hn ⊢
      omega
    exact fun n hn _ => hnn _ (hY.trans_le (mem_Ico.mp hn).1)
  have hc0 := (abs_nonneg _).trans_lt (hc 1 one_pos)
  have hmx' : (m : ℝ) ≤ X := by exact_mod_cast hmx
  have hmc : (m : ℝ) * C ≤ 2 * Y * C :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) Y]) hc0.le
  have hmain' := inverse_pair_bound hf hnn hc hp (by omega) hk hm hS
  linarith [mul_le_mul_of_nonneg_right hym' htail]

private theorem interval_upper {X Y : ℕ} (hY : 0 < Y) (hyx : Y ≤ X)
    (hxy : (X : ℝ) ≤ 1.0001 * Y) :
    ∑ n ∈ Ico Y (2 * X), log n ≤ 1.0002 * Y * (log Y + 3) := by
  have h₁ : (0 : ℝ) < Y := by positivity
  calc
    _ ≤ ∑ _ ∈ Ico Y (2 * X), (log Y + 3) := by
      apply sum_le_sum
      intro n hn
      have hn₁ : (0 : ℝ) < n := by exact_mod_cast hY.trans_le (mem_Ico.mp hn).1
      have hn₂ : (n : ℝ) < 2 * X := by exact_mod_cast (mem_Ico.mp hn).2
      refine (log_le_log hn₁ (show (n : ℝ) ≤ Y * (3 : ℝ) by linarith)).trans ?_
      rw [log_mul (by positivity) (by norm_num)]
      linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 3)]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub (by omega), Nat.cast_mul,
        Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [log_natCast_nonneg Y])

private theorem no_two_high {F G : ℕ → ℝ} {C E : ℝ} (hf : CompleteAdd F) (hg : CompleteAdd G)
    (hfn : ∀ a : ℕ, 0 < a → 0 ≤ F a) (hgn : ∀ a : ℕ, 0 < a → 0 ≤ G a)
    (hc : Bound F C) (he : Bound G E) (hs : ∀ a : ℕ, 0 < a → F a + G a = log a)
    {p q : ℕ} (hp : p.Prime) (hp' : 10000 ≤ p) (hpF : 0.9999 * log p ≤ F p)
    (hq : q.Prime) (hq' : 10000 ≤ q) (hqG : 0.9999 * log q ≤ G q) : False := by
  let B := max p q
  let R := max (4 * (B : ℝ) + 2) (10000 * (C + E + 10))
  obtain ⟨k, l, hk, hl, hrp, hrq, hclose⟩ := close_powers p q hp.one_lt hq.one_lt R
  let D := min (p ^ k) (q ^ l)
  let m := (p ^ k) ^ 32
  let n := (q ^ l) ^ 32
  let X := max m n
  let Y := D ^ 32
  have hy : Y = min m n := by
    unfold Y D m n
    rcases le_total (p ^ k) (q ^ l) with h | h
    · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_left h _)]
    rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_left h _)]
  have hD0 : 0 < D := lt_min (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hY : 0 < Y := pow_pos hD0 _
  have hr : R ≤ log D := by
    unfold D
    rcases min_choice (p ^ k) (q ^ l) with h | h
    · rwa [h]
    rwa [h]
  have hym : Y ≤ m := hy ▸ min_le_left _ _
  have hyn : Y ≤ n := hy ▸ min_le_right _ _
  have hmx : m ≤ X := le_max_left _ _
  have hnx : n ≤ X := le_max_right _ _
  have hxy : (X : ℝ) ≤ 1.0001 * Y := by
    have hX : 0 < X := hY.trans_le (hym.trans hmx)
    have hlogs : log X - log Y ≤ log 1.0001 := by
      rw [hy]
      change |log m - log n| ≤ _ at hclose
      unfold X
      rcases le_total m n with h | h
      · rw [max_eq_right h, min_eq_left h]; exact (abs_sub_le_iff.mp hclose).2
      rw [max_eq_left h, min_eq_right h]; exact (abs_sub_le_iff.mp hclose).1
    rw [← log_div (by positivity) (by positivity)] at hlogs
    exact (div_le_iff₀ (by positivity)).mp
      ((log_le_log_iff (by positivity) (by norm_num)).mp hlogs)
  obtain ⟨hB, hR⟩ := max_le_iff.mp hr
  obtain ⟨S, hS, htail⟩ := prime_tail D B hD0 hB
  have hf' := high_lower hf hfn hc hp hp' hk (rfl : m = _) hpF hY hym hmx hxy (S := S)
    (fun d hd => by
      obtain ⟨hdp, hdb, hdD⟩ := hS d hd
      have hpd := (le_max_left p q).trans_lt hdb
      exact ⟨hdp, by omega, hpd.ne, hdD.trans (min_le_left _ _)⟩)
  have hg' := high_lower hg hgn he hq hq' hl (rfl : n = _) hqG hY hyn hnx hxy (S := S)
    (fun d hd => by
      obtain ⟨hdp, hdb, hdD⟩ := hS d hd
      have hqd := (le_max_right p q).trans_lt hdb
      exact ⟨hdp, by omega, hqd.ne, hdD.trans (min_le_right _ _)⟩)
  have hsum : (∑ i ∈ Ico Y (2 * X), F i) + (∑ i ∈ Ico Y (2 * X), G i) ≤
      1.0002 * Y * (log Y + 3) := by
    rw [← sum_add_distrib]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (interval_upper hY (hym.trans hmx) hxy)
    exact fun i hi => hs _ (hY.trans_le (mem_Ico.mp hi).1)
  have ht : log D / 4 ≤ (∑ d ∈ S, F d / d) + (∑ d ∈ S, G d / d) := by
    rw [← sum_add_distrib]
    refine htail.trans (le_of_eq (sum_congr rfl ?_))
    intro d hd
    rw [← add_div, hs d (hS d hd).1.pos]
  have hlogY : log Y = 32 * log D := by simp [Y, log_pow]
  have hY' : (0 : ℝ) < Y := by positivity
  have hc0 := (abs_nonneg _).trans_lt (hc 1 one_pos)
  have he0 := (abs_nonneg _).trans_lt (he 1 one_pos)
  have hcontr : 2 * (1.0002 * (log Y + 3)) + 2 * C + 2 * E <
      2 * (0.999 * log Y) + log D / 8 := by linarith
  linarith only [hf', hg', hsum, mul_lt_mul_of_pos_left hcontr hY',
    mul_le_mul_of_nonneg_left ht hY'.le]

private theorem log_bound {f : ℕ → ℝ} {C : ℝ} (hf : CompleteAdd f) (hc : Bound f C) :
    ∃ K : ℝ, ∀ n : ℕ, 0 < n → |f n| ≤ K * log n := by
  have hc0 := (abs_nonneg _).trans_lt (hc 1 one_pos)
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  let K := (|f 2| + C) / log 2
  have hK : 0 ≤ K := by unfold K; positivity
  have hK2 : K * log 2 = |f 2| + C := div_mul_cancel₀ _ h2.ne'
  refine ⟨K, ?_⟩
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · have h := hf 1 1 one_pos one_pos
      simp at h
      simp [hn1, h]
    let a := n / 2
    have ha : 0 < a := by unfold a; omega
    have hs := ih a (by unfold a; omega) ha
    have ht : |f n - f (2 * a)| ≤ C := by
      rcases (show n = 2 * a ∨ n = 2 * a + 1 by unfold a; omega) with h | h
      · rw [h, sub_self, abs_zero]; exact hc0.le
      rw [h]; exact (hc _ (by positivity)).le
    rw [hf _ _ two_pos ha, abs_le] at ht
    have hl := log_le_log (by positivity : (0 : ℝ) < 2 * a)
      (show 2 * (a : ℝ) ≤ n by exact_mod_cast (show 2 * a ≤ n by unfold a; omega))
    rw [log_mul (by norm_num) (by positivity)] at hl
    rw [abs_le] at hs ⊢
    constructor <;> linarith [mul_le_mul_of_nonneg_left hl hK, le_abs_self (f 2), neg_le_abs (f 2)]

private theorem nonneg_of_primes {F : ℕ → ℝ} (hf : CompleteAdd F)
    (h : ∀ p : ℕ, p.Prime → 0 ≤ F p) (n : ℕ) (hn : 0 < n) : 0 ≤ F n := by
  induction n using induction_on_primes with
  | zero => omega
  | one =>
    have := hf 1 1 one_pos one_pos
    simp at this
    exact this.ge
  | prime_mul p a hp ih =>
    have ha := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
    rw [hf p a hp.pos ha]
    exact add_nonneg (h p hp) (ih ha)

private theorem zero_of_zero_prime {F : ℕ → ℝ} {C : ℝ} (hf : CompleteAdd F)
    (hnn : ∀ n : ℕ, 0 < n → 0 ≤ F n) (hc : Bound F C) {p : ℕ} (hp : p.Prime) (h : F p = 0)
    (q : ℕ) (hq : q.Prime) : F q = 0 := by
  by_cases he : p = q
  · exact he ▸ h
  by_contra hne
  have hq0 := lt_of_le_of_ne (hnn q hq.pos) (Ne.symm hne)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / F q)
  let i := (q ^ k).totient
  have hi : 0 < i := Nat.totient_pos.mpr (pow_pos hq.pos _)
  have hn := one_lt_pow₀ hp.one_lt hi.ne'
  have hdiv : q ^ k ∣ p ^ i - 1 :=
    (Nat.modEq_iff_dvd' hn.le).mp (Nat.ModEq.pow_totient
      (((Nat.coprime_primes hp hq).mpr he).pow_right k)).symm
  obtain ⟨b, hb⟩ := hdiv
  have hb0 : 0 < b := by by_contra! hu; simp [Nat.eq_zero_of_le_zero hu] at hb; omega
  have hh := hc (p ^ i - 1) (by omega)
  rw [Nat.sub_add_cancel hn.le, complete_pow hf p hp.pos, h, hb,
    hf _ _ (pow_pos hq.pos _) hb0, complete_pow hf q hq.pos, abs_lt] at hh
  linarith [(div_lt_iff₀ hq0).mp hk, hnn b hb0]

private theorem small_on_large_prime {F : ℕ → ℝ} {C : ℝ} (hf : CompleteAdd F)
    (hnn : ∀ n : ℕ, 0 < n → 0 ≤ F n) (hc : Bound F C)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ p : ℕ, p.Prime ∧ F p < ε * log p) :
    ∃ p : ℕ, p.Prime ∧ 10000 ≤ p ∧ F p ≤ 0.0001 * log p := by
  classical
  by_cases h : ∃ p : ℕ, p.Prime ∧ F p = 0
  · obtain ⟨p, hp, h₀⟩ := h
    obtain ⟨q, hq, hq'⟩ := Nat.exists_infinite_primes 10000
    exact ⟨q, hq', hq, by rw [zero_of_zero_prime hf hnn hc hp h₀ q hq']; positivity⟩
  push Not at h
  have hfin (S : Finset ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 0.0001 ∧
      ∀ p ∈ S, p.Prime → δ * log p ≤ F p := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0.0001, by norm_num, le_rfl, by simp⟩
    | @insert p S _ ih =>
      obtain ⟨δ, hδ, hb, hs⟩ := ih
      by_cases hp : p.Prime
      · have h₀ := lt_of_le_of_ne (hnn p hp.pos) (Ne.symm (h p hp))
        have hlog := log_pos (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)
        refine ⟨min δ (F p / log p), lt_min hδ (div_pos h₀ hlog),
          (min_le_left _ _).trans hb, ?_⟩
        intro q hq hq'
        rcases mem_insert.mp hq with rfl | hq
        · exact (le_div_iff₀ hlog).mp (min_le_right _ _)
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (log_natCast_nonneg q)).trans
          (hs q hq hq')
      refine ⟨δ, hδ, hb, ?_⟩
      intro q hq hq'
      exact hs q ((mem_insert.mp hq).resolve_left (by rintro rfl; contradiction)) hq'
  obtain ⟨δ, hδ, hb, hs⟩ := hfin (range 10000)
  obtain ⟨p, hp, hlt⟩ := hsmall δ hδ
  exact ⟨p, hp, le_of_not_gt fun h' => hlt.not_ge (hs p (mem_range.mpr h') hp),
    hlt.le.trans (mul_le_mul_of_nonneg_right hb (log_natCast_nonneg p))⟩

private theorem sub_log {f : ℕ → ℝ} (hf : CompleteAdd f) (A : ℝ) :
    CompleteAdd (fun n => f n - A * log n) := by
  intro a b ha hb
  dsimp
  rw [hf a b ha hb, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  ring

private theorem lower_slope {f : ℕ → ℝ} {C : ℝ} (hf : CompleteAdd f) (hc : Bound f C) :
    ∃ A : ℝ, (∀ n : ℕ, 0 < n → A * log n ≤ f n) ∧
      ∀ ε : ℝ, 0 < ε → ∃ p : ℕ, p.Prime ∧ f p - A * log p < ε * log p := by
  let S := {x : ℝ | ∃ p : ℕ, p.Prime ∧ x = f p / log p}
  obtain ⟨K, hK⟩ := log_bound hf hc
  have hb : BddBelow S := by
    refine ⟨-K, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [le_div_iff₀ (log_pos (by exact_mod_cast hp.one_lt : (1 : ℝ) < p))]
    linarith [hK p hp.pos, neg_le_abs (f p)]
  have hne : S.Nonempty := ⟨_, 2, Nat.prime_two, rfl⟩
  refine ⟨sInf S, ?_, ?_⟩
  · intro n hn
    apply sub_nonneg.mp
    apply nonneg_of_primes (sub_log hf (sInf S)) _ n hn
    intro p hp
    exact sub_nonneg.mpr ((le_div_iff₀ (log_pos (by exact_mod_cast hp.one_lt : (1 : ℝ) < p))).mp
      (csInf_le hb (show f p / log p ∈ S from ⟨_, hp, rfl⟩)))
  intro ε hε
  obtain ⟨x, ⟨p, hp, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) hε)
  refine ⟨p, hp, ?_⟩
  rw [div_lt_iff₀ (log_pos (by exact_mod_cast hp.one_lt : (1 : ℝ) < p))] at hx
  linarith

private theorem normalized {f : ℕ → ℝ} {C A w : ℝ} (hf : CompleteAdd f) (hc : Bound f C)
    (ha : ∀ n : ℕ, 0 < n → A * log n ≤ f n)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ p : ℕ, p.Prime ∧ f p - A * log p < ε * log p)
    (hw : 0 < w) :
    let F (n : ℕ) := (f n - A * log n) / w
    CompleteAdd F ∧ (∀ n : ℕ, 0 < n → 0 ≤ F n) ∧ Bound F ((C + |A| * log 2) / w) ∧
      ∃ p : ℕ, p.Prime ∧ 10000 ≤ p ∧ F p ≤ 0.0001 * log p := by
  intro F
  have hF : CompleteAdd F := by
    intro a b ha hb
    unfold F
    rw [← add_div]
    exact congrArg (· / w) (sub_log hf A a b ha hb)
  have hn (n : ℕ) (hn : 0 < n) : 0 ≤ F n := div_nonneg (sub_nonneg.mpr (ha n hn)) hw.le
  have hsteps : Bound F ((C + |A| * log 2) / w) := by
    intro n hn
    have hl : |log (n + 1 : ℕ) - log n| ≤ log 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log (by positivity) (by push_cast; linarith))),
        sub_le_iff_le_add, ← log_mul (by norm_num) (by positivity)]
      exact log_le_log (by positivity) (by exact_mod_cast (show n + 1 ≤ 2 * n by omega))
    unfold F
    rw [← sub_div, abs_div, abs_of_pos hw, div_lt_div_iff_of_pos_right hw,
      show f (n + 1) - A * log (n + 1 : ℕ) - (f n - A * log n) =
        f (n + 1) - f n - A * (log (n + 1 : ℕ) - log n) by ring]
    refine (abs_sub _ _).trans_lt (add_lt_add_of_lt_of_le (hc n hn) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
  refine ⟨hF, hn, hsteps, small_on_large_prime hF hn hsteps ?_⟩
  intro ε hε
  obtain ⟨p, hp, hh⟩ := ht (ε * w) (by positivity)
  exact ⟨p, hp, (div_lt_iff₀ hw).mpr (by linarith)⟩

/- A real-valued function on the positive integers that is additive on every product and has
bounded consecutive differences is a constant multiple of the natural logarithm. -/
theorem log_of_complete {f : ℕ → ℝ}
    (hf : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) {C : ℝ}
    (hc : ∀ n : ℕ, 0 < n → |f (n + 1) - f n| < C) :
    ∃ A : ℝ, ∀ n : ℕ, 0 < n → f n = A * log n := by
  have hg : CompleteAdd (fun n => -f n) := by
    intro a b ha hb
    simp only [hf a b ha hb, neg_add]
  have hd : Bound (fun n => -f n) C := by
    intro n hn
    rw [neg_sub_neg, abs_sub_comm]
    exact hc n hn
  obtain ⟨A, hA, ht⟩ := lower_slope hf hc
  obtain ⟨B, hB, ht'⟩ := lower_slope hg hd
  let w := -(A + B)
  by_cases hw : 0 < w
  · exfalso
    let F (n : ℕ) := (f n - A * log n) / w
    let G (n : ℕ) := (-f n - B * log n) / w
    obtain ⟨hF, hfn, hc', q, hq, hq', hqF⟩ := normalized hf hc hA ht hw
    obtain ⟨hG, hgn, hd', p, hp, hp', hpG⟩ := normalized hg hd hB ht' hw
    have hs (a : ℕ) (_ha : 0 < a) : F a + G a = log a := by
      unfold F G
      rw [← add_div, div_eq_iff hw.ne']
      unfold w
      ring
    refine no_two_high hF hG hfn hgn hc' hd' hs hp hp' ?_ hq hq' ?_
    · change G p ≤ _ at hpG
      change _ ≤ F p
      linarith [hs p hp.pos]
    change F q ≤ _ at hqF
    change _ ≤ G q
    linarith [hs q hq.pos]
  refine ⟨A, fun n hn => le_antisymm ?_ (hA n hn)⟩
  have hw' : 0 ≤ A + B := by unfold w at hw; linarith
  linarith [hB n hn, mul_nonneg hw' (log_natCast_nonneg n)]

end MathlibExt.NumberTheory.AdditiveFunctionBoundedDifferences
