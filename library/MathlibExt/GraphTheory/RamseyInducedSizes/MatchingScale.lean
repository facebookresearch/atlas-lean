/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Scales for three simultaneous degree constraints

For 65-subsets, the three degree factors and the sunflower threshold together have exponent
`3 + 65 * (19/20) = 64.75`, strictly below `65`. This leaves enough petals to lose a fifth-root
factor while retaining a three-quarters power.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Filter

private theorem power_gap (C c a b : ℝ) (hc : 0 < c) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a < c * (n : ℝ) ^ b := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (C / c), eventually_ge_atTop 1] with n hn h1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr h1
  change C / c < (n : ℝ) ^ (b - a) at hn
  have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ hc).mp hn) (Real.rpow_pos_of_pos hn0 a)
  rw [show b = a + (b - a) by ring, Real.rpow_add hn0]
  linarith only [h]

private theorem root_le {b n : ℕ} (h : b ^ 5 ≤ n) : (b : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [← Real.rpow_natCast ((n : ℝ) ^ (1/5 : ℝ)) 5, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num
  exact_mod_cast h

/-- For sets of size `N ≥ a n` with fixed `a > 0`, and exception budget `b^5 ≤ n`, for all large
`n` the 65-subset count exceeds the bad-tuple bound plus the three-coordinate sunflower cost
at `p = ⌈2 n^(19/20)⌉`. The surviving quotient `p/(b+1)` is at least `n^(3/4)`. -/
public theorem eventually_matching_budget (a : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop,
    let p := ⌈2 * (n : ℝ) ^ (19 / 20 : ℝ)⌉₊
    2 ≤ p ∧ ∀ N b : ℕ, a * n ≤ N → b ^ 5 ≤ n →
      b * n ^ 64 + (65 * n + 1) ^ 3 * (65).factorial * (p - 1) ^ 65 < N.choose 65 ∧
      (n : ℝ) ^ (3 / 4 : ℝ) * (b + 1) ≤ p := by
  let c := (a / 2) ^ (65 : ℕ) / (65).factorial
  let C : ℝ := 66 ^ (3 : ℕ) * (65).factorial * 3 ^ (65 : ℕ)
  have hc : 0 < c := div_pos (pow_pos (by positivity) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hg1 := power_gap 1 (c/2) (1/5 + 64) 65 (by positivity) (by norm_num)
  have hg2 := power_gap C (c/2) (3 + (19/20)*65) 65 (by positivity) (by norm_num)
  filter_upwards [hg1, hg2, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (130/a),
    eventually_ge_atTop 1] with n h1 h2 han hn
  let x := (n : ℝ) ^ (19 / 20 : ℝ)
  let p := ⌈2 * x⌉₊
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : 1 ≤ x := Real.one_le_rpow hn1 (by norm_num)
  have hp : 2 * x ≤ (p : ℝ) := Nat.le_ceil _
  have hp' : (p : ℝ) < 2 * x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hpn : 2 ≤ p := by exact_mod_cast (by linarith only [hp,hx] : (2 : ℝ) ≤ p)
  refine ⟨hpn, fun N b hN hb => ?_⟩
  have hb' := root_le hb
  have hlower : c * (n : ℝ) ^ (65 : ℝ) ≤ N.choose 65 := by
    have hz := (div_le_iff₀ ha).mp (show 130 / a ≤ (n : ℝ) from han)
    have hN' : 65 ≤ N + 1 := by exact_mod_cast (by linarith : (65 : ℝ) ≤ N + 1)
    have hgap : a / 2 * n ≤ ((N + 1 - 65 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hN', Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      linarith only [hz,hN]
    apply le_trans _ (Nat.pow_le_choose (α := ℝ) 65 N)
    dsimp only [c]
    rw [show (n : ℝ) ^ (65 : ℝ) = (n : ℝ) ^ (65 : ℕ) by norm_cast, div_mul_eq_mul_div, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hgap _) (Nat.cast_nonneg _)
  constructor
  · have hbad : (b : ℝ) * (n : ℝ) ^ (64 : ℕ) ≤ (n : ℝ) ^ (1/5 + 64 : ℝ) := by
      rw [Real.rpow_add hn0]
      exact_mod_cast mul_le_mul_of_nonneg_right hb' (pow_nonneg hn0.le 64)
    have hcost : ((65 * (n : ℝ) + 1) ^ 3 * (65).factorial * ((p - 1 : ℕ) : ℝ) ^ 65) ≤
        C * (n : ℝ) ^ (3 + (19/20)*65 : ℝ) := by
      have hp3 : ((p - 1 : ℕ) : ℝ) ≤ 3 * x := by
        have hle : ((p - 1 : ℕ) : ℝ) ≤ p := Nat.cast_le.mpr (Nat.sub_le ..)
        linarith only [hle, hp', hx]
      calc
        _ ≤ (66 * (n : ℝ)) ^ 3 * (65).factorial * (3 * x)^65 := by
          gcongr
          linarith
        _ = _ := by
          rw [Real.rpow_add hn0, Real.rpow_mul hn0.le]
          norm_num only [Real.rpow_ofNat]
          dsimp only [x, C]
          ring
    change b * n ^ 64 + (65 * n + 1) ^ 3 * (65).factorial * (p - 1) ^ 65 < N.choose 65
    rw [one_mul] at h1
    have hcombined := add_lt_add (hbad.trans_lt h1) (hcost.trans_lt h2)
    rw [← add_mul, show c / 2 + c / 2 = c by ring] at hcombined
    exact_mod_cast hcombined.trans_le hlower
  · apply le_trans _ hp
    have hnr : 1 ≤ (n : ℝ) ^ (1 / 5 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have heq : x = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) := by
      dsimp only [x]
      rw [← Real.rpow_add hn0]
      norm_num
    rw [heq]
    nlinarith only [mul_nonneg (Real.rpow_nonneg hn0.le (3/4)) (sub_nonneg.mpr hb'),
      mul_nonneg (Real.rpow_nonneg hn0.le (3/4)) (sub_nonneg.mpr hnr)]

end MathlibExt.GraphTheory.RamseyInducedSizes
