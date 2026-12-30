/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The logarithmic comparison

The degree `N = d * 2^d`, with `d = 2^r`, appears in both logarithmic bounds.
For the strong form it suffices to retain just `N` in the lower bound for
`log k`, since `log N` already grows faster than any polynomial in `r`.
-/

open Filter Real

namespace MathlibExt.Geometry.Equidistance

private theorem log_lower {r N p B k : ℕ} (hr : 1000 ≤ r) (hn : 0 < N) (hb : 0 < B)
    (hp : r ^ 5 * N ≤ 8 * p) (hl : log B ≤ 1000 * (r : ℝ) ^ 3)
    (hk : 2 ^ p ≤ 2 * k * (528 * B ^ 3) ^ N) : (N : ℝ) ≤ log k := by
  have hkp : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero, zero_mul] at hk
    exact (not_lt_of_ge hk) (by positivity)
  have hr' : (1000 : ℝ) ≤ r := by exact_mod_cast hr
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hp' : (r : ℝ) ^ 5 * N ≤ 8 * p := by exact_mod_cast hp
  have hlog := log_le_log (show (0 : ℝ) < 2 ^ p by positivity)
    (show (2 : ℝ) ^ p ≤ 2 * k * (528 * (B : ℝ) ^ 3) ^ N by exact_mod_cast hk)
  rw [log_pow, log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow, log_mul (by norm_num) (by positivity), log_pow] at hlog
  push_cast at hlog
  have hscale : 1000000 * (r : ℝ) ^ 3 ≤ (r : ℝ) ^ 5 := by
    rw [show 5 = 2 + 3 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hlarge : 1 ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hcost : log 528 + 3 * log B + 2 ≤ (r : ℝ) ^ 5 / 16 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 528)]
  have hgain : (r : ℝ) ^ 5 * N / 16 ≤ p * log 2 := by
    have hhalf : 1 / 2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  linarith [mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
    Real.log_two_lt_d9]

private theorem log_upper {r N B M n : ℕ} (hr : 1000 ≤ r) (hb : 0 < B) (hm : 0 < M)
    (hl : log B ≤ 1000 * (r : ℝ) ^ 3) (hl' : log M ≤ 10000 * (r : ℝ) ^ 15)
    (hn : 0 < n) (hs : (n : ℝ) ≤ (16 * B * Real.sqrt M + 1) ^ N) :
    log n ≤ N * (20000 * (r : ℝ) ^ 15) := by
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast hb
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast hm
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hbase : 16 * (B : ℝ) * Real.sqrt M + 1 ≤ 17 * B * (M : ℝ) := by
    have he : Real.sqrt M ≤ M := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hm' := mul_le_mul hB hM (by norm_num) (Nat.cast_nonneg _)
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
  have hlog := log_le_log (Nat.cast_pos.mpr hn) (hs.trans (pow_le_pow_left₀ (by positivity)
    hbase N))
  rw [log_pow, log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity)]
    at hlog
  apply hlog.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17),
    pow_le_pow_right₀ hr' (by decide : 3 ≤ 15), one_le_pow₀ (n := 15) hr']

private theorem loglog_lower {r N n : ℕ} (hd : N = 2 ^ r * 2 ^ (2 ^ r))
    (hn : (N : ℝ) ≤ log n) : (2 : ℝ) ^ r / 2 ≤ log (log n) := by
  have he : (2 : ℝ) ^ (2 ^ r : ℕ) ≤ N := by
    rw [hd, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  apply le_trans _ (log_le_log (by positivity) (he.trans hn))
  rw [log_pow, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : 1 / 2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2 : ℝ) ^ r by positivity)]

private theorem compare_logs {r N k n : ℕ} {c : ℝ} (hc : 0 < c)
    (he : 40000 * c * (r : ℝ) ^ 15 < 2 ^ r) (hd : N = 2 ^ r * 2 ^ (2 ^ r))
    (hk : (N : ℝ) ≤ log k) (hkn : k ≤ n) (hu : log n ≤ N * (20000 * (r : ℝ) ^ 15)) :
    r ≤ n ∧ (n : ℝ) ^ (c / log (log n)) < k := by
  have hN : 0 < N := by rw [hd]; positivity
  have hkp : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, log_zero] at hk
    exact (not_le_of_gt (Nat.cast_pos.mpr hN)) hk
  have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr (hkp.trans_le hkn)
  have hn := hk.trans (log_le_log (Nat.cast_pos.mpr hkp) (Nat.cast_le.mpr hkn))
  have hl := loglog_lower hd hn
  constructor
  · have hrN : r ≤ N := by
      rw [hd]
      exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hNn : (N : ℝ) ≤ n := by linarith [log_le_sub_one_of_pos hnp]
    exact hrN.trans (Nat.cast_le.mp hNn)
  · have hpos : 0 < log (log n) := lt_of_lt_of_le (by positivity) hl
    apply (log_lt_log_iff (rpow_pos_of_pos hnp _) (Nat.cast_pos.mpr hkp)).mp
    rw [log_rpow hnp, div_mul_eq_mul_div, div_lt_iff₀ hpos]
    calc
      _ ≤ c * (N * (20000 * (r : ℝ) ^ 15)) := mul_le_mul_of_nonneg_left hu hc.le
      _ < (N : ℝ) * (2 ^ r / 2) := by
        linarith [mul_lt_mul_of_pos_left he (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
      _ ≤ _ := mul_le_mul hk hl (by positivity) ((Nat.cast_nonneg _).trans hk)

/-- For each positive `c` and cutoff `n₀`, choose `r ≥ 1000` so that the following
bounds force `n ≥ n₀` and `k > n ^ (c / log (log n))`: the degree `N` is `2^r * 2^(2^r)`,
`8p ≥ r⁵ N`, `B,M` are positive integers with logarithms at most `1000 r³` and `10000 r¹⁵`,
`k ≤ n`, `2^p ≤ 2k (528 B³)^N`, and `n ≤ (16B√M+1)^N`. -/
public theorem choose_scale {c : ℝ} (hc : 0 < c) (n₀ : ℕ) :
    ∃ r : ℕ, 1000 ≤ r ∧ ∀ N p B M k n : ℕ, N = 2 ^ r * 2 ^ (2 ^ r) →
      r ^ 5 * N ≤ 8 * p → 0 < B → 0 < M → log B ≤ 1000 * (r : ℝ) ^ 3 →
      log M ≤ 10000 * (r : ℝ) ^ 15 → k ≤ n → 2 ^ p ≤ 2 * k * (528 * B ^ 3) ^ N →
      (n : ℝ) ≤ (16 * B * Real.sqrt M + 1) ^ N → n₀ ≤ n ∧ (n : ℝ) ^ (c / log (log n)) < k := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 15 (show (1 : ℝ) < 2 by norm_num)
  have he := ht.eventually_lt_const (show (0 : ℝ) < 1 / (40000 * c) by positivity)
  obtain ⟨r, hr, hr₀, he'⟩ :=
    ((eventually_ge_atTop 1000).and ((eventually_ge_atTop n₀).and he)).exists
  have he'' : 40000 * c * (r : ℝ) ^ 15 < 2 ^ r := by
    change (r : ℝ) ^ 15 / 2 ^ r < 1 / (40000 * c) at he'
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at he'
    exact he'
  refine ⟨r, hr, ?_⟩
  intro N p B M k n hd hp hb hm hl hl' hkn hk hs
  have hn : 0 < N := by rw [hd]; positivity
  have hlower := log_lower hr hn hb hp hl hk
  have hpos : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero (hkn.trans h), Nat.cast_zero, Real.log_zero] at hlower
    exact (not_le_of_gt (Nat.cast_pos.mpr hn)) hlower
  obtain ⟨h₁, h₂⟩ := compare_logs hc he'' hd hlower hkn (log_upper hr hb hm hl hl' hpos hs)
  exact ⟨hr₀.trans h₁, h₂⟩

end MathlibExt.Geometry.Equidistance
