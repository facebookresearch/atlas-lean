/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Primorial
public import MathlibExt.NumberTheory.RobinKanekoLagarias
public import MathlibExt.NumberTheory.PrimeCounting.DusartMertensReciprocalSumDefs
public import MathlibExt.NumberTheory.RobinKanekoLagariasExpFiveDivLogBoundLt
public import MathlibExt.NumberTheory.RobinKanekoLagariasExpHarmonicMulLogDivMonotoneOn
public import MathlibExt.NumberTheory.HarmonicExtensionNatCast
public import MathlibExt.NumberTheory.HarmonicExtensionLogBound
public import MathlibExt.NumberTheory.RobinKanekoLagariasLeastCounterexampleSuperabundant
public import MathlibExt.NumberTheory.RobinExceptionalCount
public import MathlibExt.NumberTheory.RobinAvoidedPrimeBounds
public import MathlibExt.NumberTheory.RobinKanekoLagariasExpHarmonicExtensionMulLogDivMonotoneOn
public import MathlibExt.NumberTheory.RobinKanekoLagariasExistsBoundMulProdSqLtExpEulerMascheroniMulLogLog
public import MathlibExt.NumberTheory.RobinKanekoLagariasHarmonicExtensionMulLogDivSqLtDeriv

import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import MathlibExt.NumberTheory.Harmonic.EulerMascheroniDecimal

/-!
# Robin's inequality for twice an odd number and for primorials

`MetaMathlibExt.robin_inequality_two_mul_odd_and_primorial` proves both families
by bounding the product of the factors `p / (p - 1)` over the smallest primes.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology Real

section Helpers

open Finset

private noncomputable def ratio (p : ℕ) : ℝ := (p : ℝ) / (p - 1)

private noncomputable def R (m : ℕ) := ∏ p ∈ m.primesLE, ratio p

private noncomputable def S (m : ℕ) := ∑ p ∈ m.primesLE, log p / p

private lemma ratio_ge {p : ℕ} (hp : p.Prime) : 1 ≤ ratio p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact (one_le_div (by linarith : 0 < (p : ℝ) - 1)).2 (by linarith)

private lemma R_mono : Monotone R := by
  intro m n h
  exact prod_le_prod_of_subset_of_one_le₀ (Nat.primesLE_mono h)
    (fun p hp => le_trans zero_le_one (ratio_ge (Nat.prime_of_mem_primesLE hp)))
    (fun p hp _ => ratio_ge (Nat.prime_of_mem_primesLE hp))

private def denom (b : ℕ) := ∏ p ∈ b.primesLE, (p - 1)

private lemma R_bound (b : ℕ) (x : ℝ) (h : (primorial b : ℝ) ≤ x * denom b) :
    R b ≤ x := by
  have hd : 0 < denom b :=
    prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primesLE hp).one_lt
  have he : R b = (primorial b : ℝ) / denom b := by
    rw [primorial_eq_prod_primesLE, denom, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    exact prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (Nat.prime_of_mem_primesLE hp).pos, Nat.cast_one, ratio]
  rw [he]
  exact (div_le_iff₀ (by positivity)).2 h

-- Integer certificates for two successive logarithms.
private lemma log_lower {x : ℝ} (_hx : 0 < x) (d k : ℕ)
    (h : (2 : ℝ) ^ d ≤ x ^ k) : 0.693 * d ≤ k * log x := by
  have ht := log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at ht
  nlinarith [mul_le_mul_of_nonneg_right (show (0.693 : ℝ) ≤ log 2 by
    linarith [log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) d)]

private lemma double_lower (x d e : ℕ) (hx : 0 < x) (h : 2 ^ d ≤ x ^ 16)
    (h' : 2 ^ e * 16000 ^ 128 ≤ (693 * d) ^ 128) (hd : 0 < d) :
    693 * (e : ℝ) / 128000 ≤ log (log x) := by
  have h₁ := log_lower (x := x) (by positivity) d 16 (by exact_mod_cast h)
  norm_num at h₁
  have hy : (0 : ℝ) < log x := by linarith [(show (0 : ℝ) < d by positivity)]
  have h₂ := log_lower hy e 128 (by
    calc
      _ ≤ (693 * (d : ℝ) / 16000) ^ 128 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        exact_mod_cast h'
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _)
  norm_num at h₂
  linarith

private lemma block (x b d e : ℕ) (hx : 0 < x) (hd : 0 < d) (h : 2 ^ d ≤ x ^ 16)
    (h' : 2 ^ e * 16000 ^ 128 ≤ (693 * d) ^ 128)
    (hr : 12800000 * primorial b ≤ 237 * 693 * e * denom b) :
    R b ≤ 2.37 * log (log x) := by
  refine le_trans (R_bound b (2.37 * (693 * (e : ℝ) / 128000)) ?_)
    (mul_le_mul_of_nonneg_left (double_lower x d e hx h h' hd) (by norm_num))
  have : (12800000 : ℝ) * primorial b ≤ 237 * 693 * e * denom b := by exact_mod_cast hr
  linarith

private lemma small_bound {m n : ℕ} (hm : m ≤ 256) (hn : 1240 ≤ n)
    (hp : primorial m ≤ n) : R m ≤ 2.37 * log (log n) := by
  have step {a b : ℕ} (ha : 1 < a) (han : a ≤ n) (hb : m ≤ b)
      (hr : R b ≤ 2.37 * log (log a)) : R m ≤ 2.37 * log (log n) := by
    have ha' : (1 : ℝ) < a := by exact_mod_cast ha
    exact (R_mono hb).trans (hr.trans (mul_le_mul_of_nonneg_left
      (log_le_log (log_pos ha') (log_le_log (by linarith) (by exact_mod_cast han)))
      (by norm_num)))
  rcases le_or_gt m 10 with h | h
  · apply step (by decide) hn h
    apply block 1240 10 164 362 <;> decide +kernel
  rcases le_or_gt m 12 with hb | h
  · apply step (a := primorial 11) (by decide +kernel) ((primorial_mono h).trans hp) hb
    apply block _ _ 178 377 <;> decide +kernel
  rcases le_or_gt m 16 with hb | h
  · apply step (a := primorial 13) (by decide +kernel) ((primorial_mono h).trans hp) hb
    apply block _ _ 237 430 <;> decide +kernel
  rcases le_or_gt m 22 with hb | h
  · apply step (a := primorial 17) (by decide +kernel) ((primorial_mono h).trans hp) hb
    apply block _ _ 303 475 <;> decide +kernel
  rcases le_or_gt m 42 with hb | h
  · apply step (a := primorial 23) (by decide +kernel) ((primorial_mono h).trans hp) hb
    apply block _ _ 443 545 <;> decide +kernel
  rcases le_or_gt m 108 with hb | h
  · apply step (a := primorial 43) (by decide +kernel) ((primorial_mono h).trans hp) hb
    apply block _ _ 856 667 <;> decide +kernel
  have hb := hm
  · apply step (a := primorial 109) (by decide +kernel) ((primorial_mono h).trans hp) hb
    apply block _ _ 2362 854 <;> decide +kernel

-- Scale the binary logarithm of p^32 to round each summand down.
private def weight (p : ℕ) := 10000 * Nat.log 2 (p ^ 32) / p

private lemma start_bound : R 256 ≤ 2.37 * S 256 := by
  have hnum : 1960000 ≤ ∑ p ∈ Nat.primesLE 256, weight p := by decide +kernel
  have hs : (1960000 : ℝ) ≤ ∑ p ∈ Nat.primesLE 256, (weight p : ℝ) := by exact_mod_cast hnum
  have hw : ∑ p ∈ Nat.primesLE 256, (weight p : ℝ) ≤ 320000 / 0.693 * S 256 := by
    rw [S, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hpos := (Nat.prime_of_mem_primesLE hp).pos
    have h := log_lower (x := p) (by positivity) (Nat.log 2 (p ^ 32)) 32
      (by exact_mod_cast Nat.pow_log_le_self 2 (show p ^ 32 ≠ 0 by positivity))
    norm_num at h
    have hdiv : (weight p : ℝ) * p ≤ 10000 * (Nat.log 2 (p ^ 32) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (10000 * Nat.log 2 (p ^ 32)) p
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have hr : primorial 256 ≤ 10 * denom 256 := by decide +kernel
  exact (R_bound 256 10 (by exact_mod_cast hr)).trans (by linarith)

private lemma factorial_upper (n : ℕ) (hn : 200 ≤ n) :
    log (n.factorial : ℝ) ≤ n * log n - 0.97 * n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := log_le_log (Stirling.stirlingSeq'_pos k)
    (Stirling.stirlingSeq'_antitone (Nat.zero_le k))
  change log (Stirling.stirlingSeq (k + 1)) ≤ log (Stirling.stirlingSeq 1) at h
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
    log_div (x := exp 1) (by positivity) (by positivity), log_exp, log_sqrt (by norm_num),
    log_mul (by norm_num) (by positivity), log_div (by positivity) (by positivity), log_exp] at h
  have hb : (200 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hl := log_le_sub_one_of_pos (show 0 < ((k + 1 : ℕ) : ℝ) / 128 by positivity)
  rw [log_div (by positivity) (by norm_num), show (128 : ℝ) = 2 ^ 7 by norm_num,
    Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  linarith [log_two_lt_d9]

private def powers : Finset ℕ := {4, 8, 16, 9, 27, 25}

private noncomputable def term (n d : ℕ) :=
  ArithmeticFunction.vonMangoldt d * ((n : ℝ) / d - 1)

private lemma powers_lower (n : ℕ) (hn : 200 ≤ n) :
    0.45 * n ≤ ∑ d ∈ powers, term n d := by
  have h₂ (k : ℕ) (hk : k ≠ 0) :
      ArithmeticFunction.vonMangoldt (2 ^ k) = log 2 := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat]
  have h₃ (k : ℕ) (hk : k ≠ 0) :
      ArithmeticFunction.vonMangoldt (3 ^ k) = log 3 := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three, Nat.cast_ofNat]
  have h₅ : ArithmeticFunction.vonMangoldt 25 = log 5 := by
    rw [show 25 = 5 ^ 2 by decide, ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 5), Nat.cast_ofNat]
  norm_num [powers, term]
  rw [show ArithmeticFunction.vonMangoldt 4 = _ from h₂ 2 (by decide),
    show ArithmeticFunction.vonMangoldt 8 = _ from h₂ 3 (by decide),
    show ArithmeticFunction.vonMangoldt 16 = _ from h₂ 4 (by decide),
    show ArithmeticFunction.vonMangoldt 9 = _ from h₃ 2 (by decide),
    show ArithmeticFunction.vonMangoldt 27 = _ from h₃ 3 (by decide), h₅]
  have hn' : (200 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right log_three_gt_d9.le (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right log_five_gt_d9.le (Nat.cast_nonneg (α := ℝ) n),
    log_two_lt_d9, log_three_lt_d9, log_five_lt_d9]

-- A term with d > n is nonpositive, so the set need not end at n.
private lemma terms_le (n : ℕ) (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d) :
    ∑ d ∈ s, term n d ≤ log (n.factorial : ℝ) := by
  let f (d : ℕ) := ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ)
  have hf : ∑ d ∈ Ioc 0 n, f d = log (n.factorial : ℝ) := by
    unfold f
    rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum, ArithmeticFunction.vonMangoldt_mul_zeta,
      ← Real.sum_log_eq_log_factorial]
    exact sum_congr rfl fun _ _ => ArithmeticFunction.log_apply
  have hle : ∑ d ∈ s, term n d ≤ ∑ d ∈ s, f d := by
    refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_
      ArithmeticFunction.vonMangoldt_nonneg
    have hd' := hs d hd
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd').mp (Nat.lt_succ_self (n / d)) |>.le
  have he : ∑ d ∈ s, f d = ∑ d ∈ s ∩ Ioc 0 n, f d := by
    symm
    refine sum_subset inter_subset_left fun d hd h => ?_
    have hdn : n < d := lt_of_not_ge fun h' => h (mem_inter.mpr ⟨hd, mem_Ioc.mpr ⟨hs d hd, h'⟩⟩)
    simp [f, Nat.div_eq_of_lt hdn]
  rw [← hf]
  exact hle.trans (he.le.trans (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun _ _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))))

-- The six prime powers contribute at least 0.45n to the factorial sum.
-- Removing them leaves enough room to absorb the rounding loss log (m#).
private lemma sum_upper (m n : ℕ) (hn : 200 ≤ n) (ht : log (primorial m) ≤ 1.4 * n) :
    S m ≤ log n := by
  have hdis : Disjoint powers m.primesLE := by
    have h : ∀ p ∈ powers, ¬ Nat.Prime p := by decide
    exact disjoint_left.mpr fun p hp hp' => h p hp (Nat.prime_of_mem_primesLE hp')
  have hu := terms_le n (powers ∪ m.primesLE) (by
    have h : ∀ p ∈ powers, 0 < p := by decide
    intro p hp
    exact (mem_union.mp hp).elim (h p) fun h' => (Nat.prime_of_mem_primesLE h').pos)
  have he : ∑ d ∈ m.primesLE, term n d = n * S m - log (primorial m) := by
    rw [S, mul_sum, primorial_eq_prod_primesLE, Nat.cast_prod, Real.log_prod,
      ← sum_sub_distrib]
    · refine sum_congr rfl fun p hp => ?_
      rw [term, ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]
      ring
    · exact fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero
  rw [sum_union hdis, he] at hu
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
  linarith [powers_lower n hn, factorial_upper n hn, Nat.cast_nonneg (α := ℝ) n]

private lemma S_le_log (m : ℕ) (hm : 256 ≤ m) : S m ≤ log m := by
  apply sum_upper m m (by omega)
  have h := log_le_log (by exact_mod_cast primorial_pos m)
    (show (primorial m : ℝ) ≤ 4 ^ m by exact_mod_cast primorial_le_four_pow m)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_pow] at h
  norm_num at h
  nlinarith [log_two_lt_d9, Nat.cast_nonneg (α := ℝ) m]

-- At a new prime p, R grows by R(p) / p and S grows by log p / p.
-- The bound S(p) ≤ log p therefore propagates the initial comparison.
-- Applying the factorial estimate again at the floor of log (m#) finishes.
private lemma large_bound (m : ℕ) (hm : 256 ≤ m) :
    R m ≤ 2.37 * log (log (primorial m)) := by
  have hr : R m ≤ 2.37 * S m := by
    induction m, hm using Nat.le_induction with
    | base => exact start_bound
    | succ m hm ih =>
      by_cases hp : Nat.Prime (m + 1)
      · have hs := S_le_log (m + 1) (by omega)
        rw [S, Nat.primesLE_succ, ite_eq_left hp, sum_insert (Nat.notMem_primesLE m)] at hs
        rw [R, S, Nat.primesLE_succ, ite_eq_left hp, prod_insert (Nat.notMem_primesLE m),
          sum_insert (Nat.notMem_primesLE m), ratio]
        change _ * R m ≤ 2.37 * (_ + S m)
        change _ + S m ≤ _ at hs
        have hpos : (1 : ℝ) < ↑(m + 1 : ℕ) := by exact_mod_cast hp.one_lt
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        have he := div_mul_cancel₀ (log (↑(m + 1 : ℕ) : ℝ))
          (show (↑(m + 1 : ℕ) : ℝ) ≠ 0 by positivity)
        linarith [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) (m + 1))]
      · simpa only [R, S, Nat.primesLE_succ, ite_eq_right hp] using ih
  have ht : 200 ≤ log (primorial m) := by
    have h : 2 ^ 300 ≤ primorial 256 := by decide +kernel
    have h' := log_lower (x := primorial m) (by exact_mod_cast primorial_pos m) 300 1
      (by rw [pow_one]; exact_mod_cast h.trans (primorial_mono hm))
    norm_num at h'
    linarith
  let n := ⌊log (primorial m)⌋₊
  have hn : 200 ≤ n := Nat.le_floor (by norm_num; exact ht)
  have hn' : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have ht' : log (primorial m) < n + (1 : ℝ) := Nat.lt_floor_add_one _
  exact hr.trans (mul_le_mul_of_nonneg_left ((sum_upper m n hn (by linarith)).trans
    (log_le_log (by positivity) (Nat.floor_le (by linarith)))) (by norm_num))

private lemma ratio_anti {p q : ℕ} (hp : p.Prime) (hpq : p ≤ q) :
    ratio q ≤ ratio p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  unfold ratio
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

-- Exchanging all primes outside the initial segment for the omitted primes
-- decreases the product of primes and increases the product of ratios.
private lemma compress (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (hne : s.Nonempty) :
    ∃ m, primorial m ≤ ∏ p ∈ s, p ∧ ∏ p ∈ s, ratio p ≤ R m := by
  let m := Nat.nth Nat.Prime (s.card - 1)
  have hm : m.Prime := Nat.prime_nth_prime _
  have hc : m.primesLE.card = s.card := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact (Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime _).trans
      (Nat.sub_add_cancel (card_pos.mpr hne))
  have hc' : (m.primesLE \ s).card = (s \ m.primesLE).card := by
    rw [card_sdiff, card_sdiff, inter_comm, hc]
  have hsmall (p : ℕ) (hp : p ∈ m.primesLE \ s) : p ≤ m :=
    (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).1
  have hbig (p : ℕ) (hp : p ∈ s \ m.primesLE) : m ≤ p :=
    le_of_not_ge fun h => (mem_sdiff.mp hp).2
      (Nat.mem_primesLE.mpr ⟨h, hs p (mem_sdiff.mp hp).1⟩)
  refine ⟨m, ?_, ?_⟩
  · rw [primorial_eq_prod_primesLE, ← prod_inter_mul_prod_sdiff m.primesLE s,
      ← prod_inter_mul_prod_sdiff s m.primesLE, inter_comm]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ ∏ _ ∈ m.primesLE \ s, m := prod_le_prod₀ (fun _ _ => Nat.zero_le _) hsmall
      _ = ∏ _ ∈ s \ m.primesLE, m := by rw [prod_const, prod_const, hc']
      _ ≤ _ := prod_le_prod₀ (fun _ _ => Nat.zero_le _) hbig
  · rw [R, ← prod_inter_mul_prod_sdiff s m.primesLE,
      ← prod_inter_mul_prod_sdiff m.primesLE s, inter_comm]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p hp =>
      zero_le_one.trans (ratio_ge (Nat.prime_of_mem_primesLE (mem_inter.mp hp).1)))
    calc
      _ ≤ ∏ _ ∈ s \ m.primesLE, ratio m :=
        prod_le_prod₀ (fun p hp => zero_le_one.trans (ratio_ge (hs p (mem_sdiff.mp hp).1)))
          (fun p hp => ratio_anti hm (hbig p hp))
      _ = ∏ _ ∈ m.primesLE \ s, ratio m := by rw [prod_const, prod_const, hc']
      _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one.trans (ratio_ge hm)) fun p hp =>
        ratio_anti (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1) (hsmall p hp)

private lemma sigma_bound (n : ℕ) (hn : n ≠ 0) :
    (ArithmeticFunction.sigma 1 n : ℝ) / n ≤ ∏ p ∈ n.primeFactors, ratio p := by
  have h := Nat.prod_factorization_pow_eq_self hn
  rw [Nat.prod_factorization_eq_prod_primeFactors] at h
  conv_lhs =>
    lhs
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  conv_lhs => rhs; rw [← h]
  rw [Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  refine prod_le_prod₀ (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  intro p hp
  have hp' : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  simp only [mul_one, Nat.cast_sum, Nat.cast_pow, ratio]
  rw [div_le_div_iff₀ (by positivity) (by linarith), geom_sum_mul, pow_succ]
  linarith

private lemma gamma_lower : 1.78 < exp eulerMascheroniConstant := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.5772) 6
  norm_num [sum_range_succ, Nat.factorial] at h
  exact lt_trans (by linarith : (1.78 : ℝ) < exp 0.5772)
    (exp_lt_exp.mpr eulerMascheroniConstant_mem_Ioo_decimal.1)

private lemma twice_odd (n : ℕ) (ho : Odd n) (hn : 620 ≤ n) :
    (ArithmeticFunction.sigma 1 (2 * n) : ℝ) <
      exp eulerMascheroniConstant * (2 * n : ℕ) * log (log (2 * n : ℕ)) := by
  have hc := Nat.coprime_two_left.mpr ho
  have hnot : 2 ∉ n.primeFactors := fun h =>
    (Nat.prime_two.coprime_iff_not_dvd.mp hc) (Nat.dvd_of_mem_primeFactors h)
  have he : (2 * n).primeFactors = insert 2 n.primeFactors := by
    rw [hc.primeFactors_mul, Nat.prime_two.primeFactors, singleton_union]
  obtain ⟨m, hm, hr⟩ := compress (2 * n).primeFactors
    (fun _ => Nat.prime_of_mem_primeFactors) (Nat.nonempty_primeFactors.mpr (by omega))
  have hp := hm.trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _))
  have hlog : 0 < log (log (2 * n : ℕ)) := by
    have h := double_lower 1240 164 362 (by decide) (by decide) (by decide +kernel) (by decide)
    exact lt_of_lt_of_le (by norm_num; norm_num at h; linarith : 0 < log (log (1240 : ℕ)))
      (log_le_log (log_pos (by norm_num)) (log_le_log (by norm_num)
        (by exact_mod_cast (show 1240 ≤ 2 * n by omega))))
  have hb : R m ≤ 2.37 * log (log (2 * n : ℕ)) := by
    rcases le_or_gt m 256 with h | h
    · exact small_bound h (by omega) hp
    have h₁ : (1 : ℝ) < primorial m := by
      exact_mod_cast (show 1 < m by omega).trans_le le_primorial_self
    exact (large_bound m h.le).trans (mul_le_mul_of_nonneg_left
      (log_le_log (log_pos h₁) (log_le_log (by linarith) (by exact_mod_cast hp))) (by norm_num))
  rw [he, prod_insert hnot, show ratio 2 = 2 by norm_num [ratio]] at hr
  have hσ : ArithmeticFunction.sigma 1 2 = 3 := by
    rw [ArithmeticFunction.sigma_one_apply]
    decide
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, hσ,
    mul_right_comm (exp _), ← div_lt_iff₀ (by positivity)]
  have hd : ((3 * ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / (2 * n : ℕ) =
      1.5 * ((ArithmeticFunction.sigma 1 n : ℝ) / n) := by
    push_cast
    ring
  rw [hd]
  linarith [sigma_bound n (by omega), mul_lt_mul_of_pos_right gamma_lower hlog]

private lemma first_primorial :
    (ArithmeticFunction.sigma 1 210 : ℝ) <
      exp eulerMascheroniConstant * (210 : ℕ) * log (log (210 : ℕ)) := by
  have hσ : ArithmeticFunction.sigma 1 210 = 576 := by
    rw [ArithmeticFunction.sigma_one_apply]
    decide +kernel
  have hl := double_lower 210 123 308 (by decide) (by decide) (by decide +kernel) (by decide)
  rw [hσ]
  norm_num at hl ⊢
  nlinarith [gamma_lower]

end Helpers

/-- **Robin's inequality for $2n$ with $n \ge 620$ odd and for primorials above $30$.** Let
$\sigma(N)$ denote the sum of the divisors of $N$ and $\gamma$ the Euler–Mascheroni constant. For
every odd natural number $n \ge 620$, Robin's inequality
$\sigma(2n) < e^{\gamma} \cdot 2n \log \log (2n)$ holds. For every natural number $m$ whose
primorial $m\# = \prod_{p \le m,\ p \text{ prime}} p$ exceeds $30$, Robin's inequality
$\sigma(m\#) < e^{\gamma} \, m\# \log \log (m\#)$ holds.

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Corollary 2
(`integers-2026-A86-cor-2`). -/
public theorem robin_inequality_two_mul_odd_and_primorial :
    (∀ n : ℕ, Odd n → 620 ≤ n →
      (ArithmeticFunction.sigma 1 (2 * n) : ℝ) <
        exp eulerMascheroniConstant * (2 * n : ℕ) * log (log (2 * n : ℕ))) ∧
    ∀ m : ℕ, 30 < primorial m →
      (ArithmeticFunction.sigma 1 (primorial m) : ℝ) <
        exp eulerMascheroniConstant * primorial m * log (log (primorial m))
    := by
  refine ⟨twice_odd, ?_⟩
  intro m hm
  by_cases h : m < 11
  · have h₇ : 7 ≤ m := by
      by_contra! h'
      exact hm.not_ge ((primorial_mono (show m ≤ 6 by omega)).trans (by decide))
    have he : primorial m = 210 := le_antisymm
      ((primorial_mono (show m ≤ 10 by omega)).trans (by decide))
      (le_trans (by decide : 210 ≤ primorial 7) (primorial_mono h₇))
    rw [he]
    exact first_primorial
  obtain ⟨n, hn⟩ := Nat.prime_two.dvd_primorial_iff.mpr (show 2 ≤ m by omega)
  have hsq := squarefree_primorial m
  have hl := primorial_mono (show 11 ≤ m by omega)
  rw [hn] at hsq hl ⊢
  rw [show primorial 11 = 2310 by decide] at hl
  apply twice_odd n _ (by omega)
  apply Nat.coprime_two_left.mp
  exact Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
    Nat.prime_two.ne_one (Nat.isUnit_iff.mp (hsq 2 (mul_dvd_mul_left 2 hd)))

end

end MetaMathlibExt
