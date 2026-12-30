/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Parameter estimates for rich-set extraction

A reciprocal density threshold depending only on the Ramsey constant makes the neighbourhood
trace bound smaller than the eighth root of the ambient order. The eighth-root batches also fit
inside the fifth-root exception budget of a linear-size reservoir.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Filter

private theorem log_small {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ c * (n : ℝ) ^ a := by
  have ht := ((isLittleO_log_rpow_atTop ha).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound hc
  filter_upwards [ht] with n hn
  simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.log_natCast_nonneg n),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a)] using hn

private theorem exp_headroom (C : ℝ) (hC : 0 < C) :
    ∃ q : ℕ, 100 ≤ q ∧ 2000 * C * (1 + Real.log q) ≤ q := by
  have hlog := log_small (a := 1) one_pos (show 0 < 1 / (4000 * C) by positivity)
  have hlin := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4000 * C)
  have he : ∀ᶠ q : ℕ in atTop, 100 ≤ q ∧ 2000 * C * (1 + Real.log q) ≤ q := by
    filter_upwards [hlog, hlin, eventually_ge_atTop 100] with q hq hCq h100
    rw [Real.rpow_one, one_div_mul_eq_div] at hq
    have hmul := (le_div_iff₀ (by positivity : 0 < 4000 * C)).mp hq
    exact ⟨h100, by linarith only [hmul, hCq]⟩
  exact he.exists

/-- For each positive `C` one integer `q ≥ 100` works for all large orders `n`: the common
homogeneous-set cutoff `L = ⌈C log n⌉` and the trace bound `(e q)^(2 ⌈20 L/q⌉)` are both at
most `n^(1/8)`. -/
public theorem exists_trace_scale (C : ℝ) (hC : 0 < C) :
    ∃ q : ℕ, 100 ≤ q ∧ ∀ᶠ n : ℕ in atTop,
      let L := ⌈C * Real.log n⌉₊
      (L : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) ∧
        (Real.exp 1 * q) ^ (2 * ⌈20 * (L : ℝ) / q⌉₊) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
  obtain ⟨q, hq, hwidth⟩ := exp_headroom C hC
  refine ⟨q, hq, ?_⟩
  have he : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hlog := log_small (a := 1 / 8) (by norm_num) (show 0 < 1 / (2 * C) by positivity)
  have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    ((q : ℝ) / C)
  filter_upwards [hlog, ht, eventually_ge_atTop 1] with n hlog hlarge hn
  let L := ⌈C * Real.log n⌉₊
  let s := ⌈20 * (L : ℝ) / q⌉₊
  have hl : (L : ℝ) < C * Real.log n + 1 := Nat.ceil_lt_add_one
    (mul_nonneg hC.le (Real.log_natCast_nonneg _))
  change (q : ℝ) / C ≤ Real.log n at hlarge
  have hbig := (div_le_iff₀ hC).mp hlarge
  have hL : (L : ℝ) ≤ 2 * (C * Real.log n) := by linarith only [hl, hbig, he]
  have hs : (s : ℝ) < 20 * (L : ℝ) / q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hcut : (s : ℝ) * q ≤ 41 * (C * Real.log n) := by
    have h := (lt_div_iff₀ hq0).mp (show (s : ℝ) - 1 < 20 * (L : ℝ) / q by linarith only [hs])
    linarith only [h, hbig, hL]
  constructor
  · rw [one_div_mul_eq_div] at hlog
    linarith only [hL, (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hlog]
  · change (Real.exp 1 * q) ^ (2 * s) ≤ (n : ℝ) ^ (1 / 8 : ℝ)
    rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < n)),
      ← Real.exp_log (pow_pos (show 0 < Real.exp 1 * q by positivity) (2 * s)),
      Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' hq0.ne', Real.log_exp,
      Nat.cast_mul, Nat.cast_ofNat, Real.exp_le_exp]
    have hpos : 0 ≤ 1 + Real.log q := by linarith [Real.log_natCast_nonneg q]
    apply le_of_mul_le_mul_right (a := (q : ℝ)) _ hq0
    nlinarith only [mul_le_mul_of_nonneg_right hcut hpos,
      mul_le_mul_of_nonneg_right hwidth (Real.log_natCast_nonneg n),
      mul_nonneg (mul_nonneg hC.le (Real.log_natCast_nonneg n)) hpos]

/-- For fixed `D,d > 0` and all large `n`, the reservoir target `K = ⌈n/(2D)⌉` is at most
`n/D`. It contains both `2 d m` and `(2m)^5` vertices for batch size `m = ⌈n^(1/8)⌉`. -/
public theorem eventually_reservoir_scale (D d : ℕ) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let m := ⌈(n : ℝ) ^ (1 / 8 : ℝ)⌉₊
      let K := ⌈(n : ℝ) / (2 * D)⌉₊
      D * K ≤ n ∧ d * (2 * m) ≤ K ∧ (2 * m) ^ 5 ≤ K := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (2048 * (D : ℝ)), ht.eventually_ge_atTop d,
    eventually_ge_atTop (2 * D)] with n hlarge hdz hn
  let z := (n : ℝ) ^ (1 / 8 : ℝ)
  let m := ⌈z⌉₊
  let K := ⌈(n : ℝ) / (2 * D)⌉₊
  change 2048 * (D : ℝ) ≤ z at hlarge
  change (d : ℝ) ≤ z at hdz
  have hDp : (0 : ℝ) < D := by exact_mod_cast hD
  have hDone : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hz : 1 ≤ z := by linarith
  have hK := Nat.le_ceil ((n : ℝ) / (2 * D))
  have hK' : (K : ℝ) < (n : ℝ) / (2 * D) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm : (m : ℝ) < z + 1 := Nat.ceil_lt_add_one (by linarith)
  have hpow : z ^ 8 = (n : ℝ) := by
    dsimp only [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hcub : 2048 * (D : ℝ) ≤ z ^ 3 := by
    apply hlarge.trans
    simpa only [pow_one] using pow_le_pow_right₀ hz (by decide : 1 ≤ 3)
  have h5 : (4 * z) ^ 5 ≤ (K : ℝ) := by
    apply le_trans _ hK
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← hpow]
    nlinarith only [mul_le_mul_of_nonneg_right hcub (by positivity : 0 ≤ z ^ 5)]
  have hm5 : (2 * m) ^ 5 ≤ K := by
    exact_mod_cast (pow_le_pow_left₀ (n := 5) (by positivity : 0 ≤ 2 * (m : ℝ))
      (by linarith : 2 * (m : ℝ) ≤ 4 * z)).trans h5
  change D * K ≤ n ∧ d * (2 * m) ≤ K ∧ (2 * m) ^ 5 ≤ K
  refine ⟨?_, ?_, hm5⟩
  · have hc := (lt_div_iff₀ (show 0 < 2 * (D : ℝ) by positivity)).mp
      (show (K : ℝ) - 1 < (n : ℝ) / (2 * D) by linarith only [hK'])
    have hn' : 2 * (D : ℝ) ≤ n := by exact_mod_cast hn
    exact_mod_cast (by linarith only [hc, hn'] : (D : ℝ) * K ≤ n)
  · have hdm : d ≤ m := by exact_mod_cast hdz.trans (Nat.le_ceil z)
    have hm0 : 0 < m := Nat.ceil_pos.mpr (by linarith)
    apply le_trans _ hm5
    calc
      d * (2 * m) ≤ (2 * m) ^ 2 := by nlinarith only [Nat.mul_le_mul_right m hdm, Nat.zero_le (m^2)]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

end MathlibExt.GraphTheory.RamseyInducedSizes
