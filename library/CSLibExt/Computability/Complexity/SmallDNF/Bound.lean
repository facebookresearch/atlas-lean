/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Choosing the certificate width and the final dimension

The cost of listing the gates is controlled by the logarithm of the ratio of size to
input count. The depth term absorbs the loss from reducing the dimension at every level.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.SmallDNF

open Real

private lemma width_log {d B k : ℝ} (hd : 0 < d) (hB : 0 < B) (hk : 0 < k)
    (h : k ≤ 257 * B) : d * logb 2 k ≤ 9 * d + d * logb 2 d + 2 * B := by
  have h₂ : (1 : ℝ) < 2 := by norm_num
  have aux : logb 2 (B / d) ≤ 2 * (B / d) := by
    have hp : 0 < B / d := by positivity
    rw [logb, div_le_iff₀ (log_pos h₂)]
    nlinarith [log_le_sub_one_of_pos hp, mul_lt_mul_of_pos_left log_two_gt_d9 hp]
  rw [logb_div hB.ne' hd.ne'] at aux
  have hle := logb_le_logb_of_le h₂ hk (h.trans
    (mul_le_mul_of_nonneg_right (by norm_num : (257 : ℝ) ≤ 2 ^ 9) hB.le))
  rw [logb_mul (by norm_num) hB.ne', logb_pow, logb_self_eq_one h₂] at hle
  have h' : logb 2 k ≤ 9 + logb 2 d + 2 * (B / d) := by push_cast at hle; linarith
  apply (mul_le_mul_of_nonneg_left h' hd.le).trans
  exact le_of_eq (by field_simp)

private lemma budget {d k : ℕ} {R B : ℝ} (hd : 2 ≤ d) (hR : 1 ≤ R)
    (he : B = logb 2 R + d * logb 2 d) (hk : 0 < k)
    (hlo : 256 * B ≤ k) (hhi : (k : ℝ) ≤ 257 * B) :
    R * (2 ^ 33 * (2 ^ 33 * (k : ℝ)) ^ (d - 1)) ≤ 2 ^ k := by
  have h₂ : (1 : ℝ) < 2 := by norm_num
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hr := logb_nonneg h₂ hR
  have hl : 1 ≤ logb 2 d := (logb_self_eq_one h₂).symm.le.trans
    (logb_le_logb_of_le h₂ (by norm_num) hd')
  have hB : (d : ℝ) ≤ B := by nlinarith
  have hlog := width_log hd0 (hd0.trans_le hB) hk0 hhi
  have hp : 0 < R := by linarith
  rw [← rpow_natCast 2 k, ← logb_le_iff_le_rpow h₂ (by positivity),
    logb_mul hp.ne' (by positivity),
    logb_mul (by positivity) (by positivity), logb_pow, logb_pow,
    logb_mul (by positivity) hk0.ne', logb_pow, logb_self_eq_one h₂]
  have ht : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  have hn := logb_nonneg h₂ (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  push_cast
  linarith [mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ 33 + logb 2 k)]

private lemma denominator {d k : ℕ} {B : ℝ} (hd : 2 ≤ d) (hk : (k : ℝ) ≤ 257 * B) :
    2 ^ 33 * (2 ^ 33 * (k : ℝ)) ^ (d - 1) ≤ (257 * ((2 : ℝ) ^ 33) ^ 2 * B) ^ (d - 1) := by
  have h₁ : (2 : ℝ) ^ 33 ≤ (2 ^ 33) ^ (d - 1) := by
    simpa only [pow_one] using pow_le_pow_right₀
      (by norm_num : (1 : ℝ) ≤ 2 ^ 33) (show 1 ≤ d - 1 by omega)
  apply (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith

/-- For `1 ≤ n ≤ s` and `d ≥ 2`, set `B = log₂(s/n) + d log₂ d` and
`μ = 1 / (257 * (2^33)^2 * B)^(d-1)`. There exist natural numbers `k > 0` and `r` with
`2^33 * ((2^33 * k)^(d-1) * r) ≤ n`, `s ≤ 2 * r * 2^k` if `r > 0`, and
`2^(n-r) ≤ 2 * 2^(n * (1 - μ))`. -/
theorem parameters {n s d : ℕ} (hn : 1 ≤ n) (hs : n ≤ s) (hd : 2 ≤ d) :
    let B := logb 2 ((s : ℝ) / n) + d * logb 2 d
    let μ : ℝ := 1 / (257 * ((2 : ℝ) ^ 33) ^ 2 * B) ^ (d - 1)
    ∃ k r : ℕ, 0 < k ∧ 2 ^ 33 * ((2 ^ 33 * k) ^ (d - 1) * r) ≤ n ∧
      (0 < r → s ≤ 2 * r * 2 ^ k) ∧ (2 : ℝ) ^ (n - r : ℕ) ≤ 2 * 2 ^ ((n : ℝ) * (1 - μ)) := by
  intro B μ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : 1 ≤ (s : ℝ) / n := (one_le_div hn').mpr (by exact_mod_cast hs)
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hB : 1 ≤ B := by
    have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ d by exact_mod_cast hd)
    rw [logb_self_eq_one (by norm_num)] at h
    unfold B
    exact le_add_of_nonneg_of_le (logb_nonneg (by norm_num) hR) (one_le_mul_of_one_le_of_one_le
      hd'.le h)
  let k := ⌈256 * B⌉₊
  have hlo : 256 * B ≤ k := Nat.le_ceil _
  have hk : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have hhi : (k : ℝ) ≤ 257 * B := by
    have hh : (k : ℝ) < 256 * B + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  let M := 2 ^ 33 * (2 ^ 33 * k) ^ (d - 1)
  have hM : 0 < M := by unfold M; positivity
  let r := n / M
  have hr : M * r ≤ n := Nat.mul_div_le _ _
  have hnr : n < (r + 1) * M := (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self r)
  have hmr : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨k, r, hk, by rwa [← mul_assoc], ?_, ?_⟩
  · intro hpos
    have hnM : (n : ℝ) ≤ 2 * r * M := by
      exact_mod_cast hnr.le.trans (Nat.mul_le_mul_right M (show r + 1 ≤ 2 * r by omega))
    have hb : (s : ℝ) / n * M ≤ 2 ^ k := by
      unfold M
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact budget hd hR (B := B) rfl hk hlo hhi
    have hmul := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 * r by positivity)
    have hh : (s : ℝ) ≤ 2 * r * 2 ^ k := by
      calc
        _ = s / (n : ℝ) * n := (div_mul_cancel₀ _ hn'.ne').symm
        _ ≤ s / (n : ℝ) * (2 * r * M) := mul_le_mul_of_nonneg_left hnM (by positivity)
        _ = 2 * (r : ℝ) * (s / (n : ℝ) * M) := by ring
        _ ≤ _ := hmul
    exact_mod_cast hh
  · have hden : (M : ℝ) ≤ (257 * ((2 : ℝ) ^ 33) ^ 2 * B) ^ (d - 1) := by
      unfold M
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact denominator hd hhi
    have hmu : n * μ ≤ (r : ℝ) + 1 := by
      apply (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hmr hden)
        (Nat.cast_nonneg n)).trans
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hmr]
      exact_mod_cast hnr.le
    have hrn : r ≤ n := (Nat.le_mul_of_pos_left _ hM).trans hr
    rw [← rpow_natCast, Nat.cast_sub hrn]
    apply le_trans _ (le_of_eq (show (2 : ℝ) ^ (1 + n * (1 - μ)) = 2 * 2 ^ (n * (1 - μ)) by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith

end Cslib.Complexity.Classes.SmallDNF
