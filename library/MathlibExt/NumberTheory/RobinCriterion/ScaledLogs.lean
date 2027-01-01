/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-!
# Integer bounds for logarithms at scale ten million

Round each of fifteen series terms down separately. For the lower bound on `log(a/b)` with
`0 < b ≤ a`, first extract a power of two. For the upper bound at `1+1/t` with `t ≥ 2`, the
series parameter `1/(t+1)` is at most one third.
-/

namespace MetaMathlibExt.Robin

/-- Sum of the first `n` terms of the logarithmic series in `(a-b)/a` for
`0 < b ≤ a`, scaled by ten million and rounded down term by term. -/
@[expose] public def partialLog (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => partialLog a b k + 10000000 * (a - b) ^ (k + 1) / (a ^ (k + 1) * (k + 1))

/-- Scaled lower estimate for `log (a/b)` when `0 < b ≤ a`. -/
@[expose] public def lowerLog (a b : ℕ) : ℕ :=
  let k := Nat.log2 (a / b)
  k * 6931471 + partialLog a (b * 2 ^ k) 15

private theorem round_bounds (m n : ℕ) (hn : 0 < n) :
    ((m / n : ℕ) : ℝ) ≤ m / (n : ℝ) ∧ m / (n : ℝ) ≤ ((m / n : ℕ) : ℝ) + 1 := by
  have hn' : 0 < (n : ℝ) := by positivity
  rw [le_div_iff₀ hn', div_le_iff₀ hn', mul_comm _ (n : ℝ)]
  constructor
  · exact_mod_cast (show n * (m / n) ≤ m by rw [mul_comm]; exact Nat.div_mul_le_self _ _)
  · rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ m hn).le

private theorem partial_bounds {a b : ℕ} (hb : 0 < b) (ha : b ≤ a) (n : ℕ) :
    let s := 10000000 * ∑ i ∈ Finset.range n,
      (((a : ℝ) - b) / a) ^ (i + 1) / (i + 1 : ℝ)
    (partialLog a b n : ℝ) ≤ s ∧ s ≤ partialLog a b n + (n : ℝ) := by
  induction n with
  | zero => simp [partialLog]
  | succ k ih =>
    have h := round_bounds (10000000 * (a - b) ^ (k + 1)) (a ^ (k + 1) * (k + 1))
      (by have := hb.trans_le ha; positivity)
    push_cast [Nat.cast_sub ha] at h
    simp only [partialLog, Finset.sum_range_succ, mul_add (10000000 : ℝ), Nat.cast_add,
      Nat.cast_one]
    dsimp only at ih
    rw [div_pow, div_div, ← mul_div_assoc]
    constructor <;> linarith [ih.1, ih.2, h.1, h.2]

private theorem partial_lower {a b : ℕ} (hb : 0 < b) (ha : b ≤ a) :
    (partialLog a b 15 : ℝ) ≤ 10000000 * Real.log (a / (b : ℝ)) := by
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast hb.trans_le ha
  have hb0 : 0 < (b : ℝ) := by positivity
  let q := ((a : ℝ) - b) / a
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ha)) ha0.le
  have hq' : q < 1 := (div_lt_one ha0).mpr (by linarith)
  have h := sum_le_hasSum (Finset.range 15) (fun _ _ => by positivity)
    (Real.hasSum_pow_div_log_of_abs_lt_one (x := q) (by rwa [abs_of_nonneg hq]))
  rw [show 1 - q = ((a : ℝ) / b)⁻¹ by unfold q; field_simp; ring, Real.log_inv, neg_neg] at h
  exact (partial_bounds hb ha 15).1.trans (mul_le_mul_of_nonneg_left h (by norm_num))

/-- For `0 < b ≤ a`, the integer estimate divided by ten million is at most
`log (a/b)`. -/
public theorem lowerLog_le {a b : ℕ} (hb : 0 < b) (ha : b ≤ a) :
    (lowerLog a b : ℝ) ≤ 10000000 * Real.log (a / (b : ℝ)) := by
  let k := Nat.log2 (a / b)
  have h : b * 2 ^ k ≤ a := by
    rw [mul_comm, ← Nat.le_div_iff_mul_le hb]
    unfold k
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (Nat.div_pos ha hb).ne'
  have hp := partial_lower (by positivity) h
  have ha' := hb.trans_le ha
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at hp
  change ((k * 6931471 + partialLog a (b * 2 ^ k) 15 : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Real.log_div (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)]

/-- For `t ≥ 2`, adding sixteen units after rounding gives an upper bound on
ten million times `log (1+1/t)`. -/
public theorem increment_upper {t : ℕ} (ht : 2 ≤ t) :
    10000000 * Real.log (1 + 1 / (t : ℝ)) ≤ (partialLog (t + 1) t 15 : ℝ) + 16 := by
  have ht0 : 0 < t := by omega
  have ht' : 2 ≤ (t : ℝ) := by exact_mod_cast ht
  let q := 1 / ((t : ℝ) + 1)
  have hq : 0 < q := by unfold q; positivity
  have hu : q ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h := Real.abs_log_sub_add_sum_range_le (by rw [abs_of_pos hq]; linarith) 15
  rw [abs_of_pos hq] at h
  have htail : q ^ (15 + 1) / (1 - q) ≤ 1 / 10000000 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - q)]
    linarith [pow_le_pow_left₀ hq.le hu 16]
  have hr := (partial_bounds ht0 (Nat.le_succ t) 15).2
  simp only [Nat.cast_succ, add_sub_cancel_left] at hr
  have he := (abs_le.mp (h.trans htail)).1
  rw [show 1 - q = (1 + 1 / (t : ℝ))⁻¹ by unfold q; field_simp; ring, Real.log_inv] at he
  unfold q at he
  linarith

end MetaMathlibExt.Robin
