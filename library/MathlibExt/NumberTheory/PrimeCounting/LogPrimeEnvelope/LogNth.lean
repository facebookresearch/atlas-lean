/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Abel
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.LogSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A logarithmic bound for the nth prime

Set `t = log n / 0.914`. To find at least `n` primes up to `exp t`, compare
the normalized count against `t / exp (0.086 * t)`. This last ratio decreases
on the range in question. Up to 46 we use the integral estimate and beyond
46 the existing linear lower bound for theta suffices.
-/

namespace MetaMathlibExt

open Real

namespace LogPrimeEnvelope

private theorem cutoff {n : ℕ} (hn : 234057667276344608 ≤ n) :
    43.757 ≤ log n / 0.914 := by
  have h := (log_bounds (d := 234057667276344608) (by decide) (by decide)).1
  have he : 3999389800000000 ≤ upper 234057667276344608 - 10000000 := by decide +kernel
  have hh := Nat.cast_le (α := ℝ) |>.mpr he
  have hm := log_le_log (by norm_num : (0 : ℝ) < ↑(234057667276344608 : ℕ))
    (Nat.cast_le.mpr hn)
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 0.914)]
  norm_num only [Nat.cast_ofNat] at hh h hm
  linarith

private theorem first_anchor : (43.757 : ℝ) ≤ 1.016 * exp (0.086 * 43.757) := by
  have h := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.086 * 43.757) 15
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem second_anchor : (44 : ℝ) ≤ 1.014 * exp (0.086 * 44) := by
  have h := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.086 * 44) 15
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem last_anchor : (46 : ℝ) ≤ 0.91 * exp (0.086 * 46) := by
  have h := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.086 * 46) 15
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem extend_ratio {s c t : ℝ} (hs : 12 ≤ s) (hst : s ≤ t)
    (h : s ≤ c * exp (0.086 * s)) : t ≤ c * exp (0.086 * t) := by
  have he := add_one_le_exp (0.086 * (t - s))
  calc
    t ≤ s * (0.086 * (t - s) + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hst)]
    _ ≤ s * exp (0.086 * (t - s)) := mul_le_mul_of_nonneg_left he (by linarith)
    _ ≤ c * exp (0.086 * s) * exp (0.086 * (t - s)) :=
      mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← exp_add]; ring_nf

private theorem lower_on_interval {x b : ℝ} (hx : 10 ^ 19 ≤ x)
    (hb : log x ≤ b) (hb' : b ≤ 46) :
    0.9925 * (1 + 1 / b + 2 / b ^ 2 - b * 10 ^ 13 / 10 ^ 19) ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x / x := by
  have hl := log_pos (show 1 < x by linarith)
  have hb₀ := hl.trans_le hb
  refine le_trans ?_ (count_lower (by linarith : 10 ^ 16 ≤ x) (hb.trans hb'))
  gcongr

private theorem normalized_count {x : ℝ} (hx : 10 ^ 19 ≤ x) (ht : 43.757 ≤ log x) :
    log x / exp (0.086 * log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x / x := by
  by_cases h₁ : log x ≤ 44
  · refine le_trans ((div_le_iff₀ (exp_pos _)).mpr
      (extend_ratio (by norm_num) ht first_anchor)) ?_
    exact le_trans (by norm_num) (lower_on_interval hx h₁ (by norm_num))
  by_cases h₂ : log x ≤ 46
  · refine le_trans ((div_le_iff₀ (exp_pos _)).mpr
      (extend_ratio (by norm_num) (le_of_not_ge h₁) second_anchor)) ?_
    exact le_trans (by norm_num) (lower_on_interval hx h₂ le_rfl)
  refine le_trans ((div_le_iff₀ (exp_pos _)).mpr
    (extend_ratio (by norm_num) (le_of_not_ge h₂) last_anchor)) ?_
  rw [le_div_iff₀ (by linarith : 0 < x)]
  exact (ExplicitPrimeEstimates.theta_bounds_of_65536_le x (by linarith)).2.trans
    (Chebyshev.theta_le_pi_mul_log' x)

private theorem enough_primes {n : ℕ} (hn : 234057667276344608 ≤ n) :
    n ≤ Nat.primeCounting ⌊exp (log n / 0.914)⌋₊ := by
  let x := exp (log n / 0.914)
  have hx₀ : 0 < x := exp_pos _
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : log x = log n / 0.914 := log_exp _
  have ht : 43.757 ≤ log x := he.symm ▸ cutoff hn
  have hx : 10 ^ 19 ≤ x := by
    rw [← log_le_log_iff (by norm_num : (0 : ℝ) < 10 ^ 19) hx₀, log_pow, log_ten_eq]
    norm_num
    linarith [log_two_lt_d9, log_five_lt_d9]
  have hn' : x / exp (0.086 * log x) = n := by
    calc
      _ = exp (log x - 0.086 * log x) := by rw [exp_sub, exp_log hx₀]
      _ = exp (log n) := by rw [he]; congr 1; ring
      _ = _ := exp_log hn₀
  have h := (le_div_iff₀ hx₀).mp (normalized_count hx ht)
  rw [show log x / exp (0.086 * log x) * x = x / exp (0.086 * log x) * log x by ring,
    hn'] at h
  exact Nat.cast_le.mp (le_of_mul_le_mul_right h (by linarith : 0 < log x))

end LogPrimeEnvelope

/-- **Lower bound for $\log n$ in terms of the logarithm of the $n$-th prime.** Let $p_n$ denote
the $n$-th prime, so that $p_1 = 2$. For every integer $n \ge 234057667276344608$,
$\log n \ge 0.914 \log p_n$.

Source: Qianxi Zhang and Xinhua Xiong, *New Refinements of Mandl's Inequality*,
INTEGERS 25 (2025), Article A58, Lemma 6, inequality (15) (`integers-2025-A58-lem-6`). -/
public theorem mul_log_nthPrime_le_log (n : ℕ) (hn : 234057667276344608 ≤ n) :
    0.914 * Real.log (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ Real.log n := by
  have h := LogPrimeEnvelope.enough_primes hn
  have hp : Nat.nth Nat.Prime (n - 1) ≤ ⌊exp (log n / 0.914)⌋₊ := by
    apply Nat.le_of_lt_succ
    apply (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp
    exact lt_of_lt_of_le (by omega : n - 1 < n) h
  have hpos := (Nat.prime_nth_prime (n - 1)).pos
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 0.914),
    Real.log_le_iff_le_exp (by positivity)]
  exact (Nat.cast_le.mpr hp).trans (Nat.floor_le (exp_pos _).le)

end MetaMathlibExt
