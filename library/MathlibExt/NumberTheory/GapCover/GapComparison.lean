/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.CoverLength
import Mathlib.Tactic

/-!
# Comparison at the gap index

For large enough arguments the length multiplier is nondecreasing.
A fixed factor of 200 in its argument then costs at most a factor
of 400. This suffices to pass from the logarithmic parameter `log R`
to the double logarithm of the gap index.
-/

open Real Filter

namespace MathlibExt.NumberTheory.GapCover

private lemma stretch_mono {u v : ℝ} (hu : 0 < u) (hl : 2 ≤ log u) (huv : u ≤ v) :
    stretch u ≤ stretch v := by
  have hv := hu.trans_le huv
  have hu' : 0 < log u := by linarith
  have hl' := log_le_log hu huv
  have hv' := hu'.trans_le hl'
  have hab : u / (log u) ^ 2 ≤ v / (log v) ^ 2 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_pow, log_pow]
    have hr := log_le_sub_one_of_pos (by positivity : 0 < log v / log u)
    rw [log_div hv'.ne' hu'.ne'] at hr
    have hr' := (le_div_iff₀ hu').mp (le_sub_iff_add_le.mp hr)
    have h := sub_nonneg.mpr (log_le_log hu' hl')
    push_cast
    linarith [mul_le_mul_of_nonneg_right hl h]
  unfold stretch
  rw [mul_div_right_comm, mul_div_right_comm v]
  exact mul_le_mul hab (log_le_log hu' hl') (log_nonneg (by linarith)) (by positivity)

private lemma stretch_mul {T : ℝ} (ht : LargeScale T) (h : 200 ≤ T) :
    stretch (200 * T) ≤ 400 * stretch T := by
  have hp : 0 < T := by linarith
  have hl : 0 < log T := zero_lt_one.trans_le ht.first
  have hm := log_le_log hp (show T ≤ 200 * T by linarith)
  have hn : log (200 * T) ≤ 2 * log T := by
    rw [log_mul (by norm_num) hp.ne']
    linarith [log_le_log (by norm_num : (0 : ℝ) < 200) h]
  have hw : log (log (200 * T)) ≤ 2 * log (log T) := by
    refine (log_le_log (hl.trans_le hm) hn).trans ?_
    rw [log_mul (by norm_num) hl.ne']
    linarith [ht.second, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold stretch
  rw [← mul_div_assoc]
  apply div_le_div₀ (by have := ht.second; positivity) _ (by positivity)
    (pow_le_pow_left₀ hl.le hm 2)
  linarith [mul_le_mul_of_nonneg_left hw hp.le]

/-- For positive `c` and sufficiently large natural `R`, every natural
`n` with `log n > 1`, triple logarithm at least 2 and `log n ≤ 4 (10000 R¹⁰⁰)`
satisfies `c log n log log n log log log log n / (log log log n)² ≤ coverLength (16000000 c) R`. -/
public theorem eventually_gapComparison {c : ℝ} (hc : 0 < c) :
    ∀ᶠ R : ℕ in atTop, ∀ n : ℕ, 1 < log n → 2 ≤ log (log (log n)) →
      log n ≤ 4 * ((10000 * R ^ 100 : ℕ) : ℝ) →
      c * log n * log (log n) * log (log (log (log n))) / (log (log (log n))) ^ 2 ≤
        (coverLength (16000000 * c) R : ℝ) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually eventually_largeScale, ht.eventually_ge_atTop 40000,
    eventually_gt_atTop 1] with R hs hr hR n hn hl hu
  change 40000 ≤ log R at hr
  change LargeScale (log R) at hs
  have hn' := zero_lt_one.trans hn
  have hu' : log n ≤ 40000 * (R : ℝ) ^ 100 := by push_cast at hu; linarith
  have hx : log (log n) ≤ 200 * log R := by
    refine (log_le_log hn' hu').trans ?_
    rw [log_mul (by norm_num) (by positivity), log_pow]
    push_cast
    linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 40000)]
  have hp := log_pos hn
  have hf := (stretch_mono hp hl hx).trans (stretch_mul hs (by linarith))
  have hf' : 0 ≤ stretch (log (log n)) := by
    unfold stretch
    have := log_nonneg (show 1 ≤ log (log (log n)) by linarith)
    positivity
  refine le_trans ?_ (Nat.le_ceil _)
  calc
    _ = c * log n * stretch (log (log n)) := by unfold stretch; ring
    _ ≤ c * (40000 * (R : ℝ) ^ 100) * (400 * stretch (log R)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu' hc.le) hf hf' (by positivity)
    _ = _ := by ring

end MathlibExt.NumberTheory.GapCover
