/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Fibers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two bounds for the numerator

Below 262144 a constant suffices. Above this cutoff the logarithm
of the prime grows at most linearly in the eighth root of its ratio
to the cutoff. This gives a useful bound for the quadratic numerator.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Real

variable {p q : ℕ}

/-- Eighth root of the ratio to 262144. -/
def scale (p : ℕ) : ℝ := ((p : ℝ) / 262144) ^ (1 / 8 : ℝ)

/-- At or above the cutoff the eighth root is at least one. -/
theorem one_le_scale (hp : 262144 ≤ p) : 1 ≤ scale p := by
  apply one_le_rpow _ (by norm_num)
  rw [le_div_iff₀ (by norm_num), one_mul]
  exact_mod_cast hp

/-- The eighth root is monotone in its natural number argument. -/
theorem scale_mono (h : p ≤ q) : scale p ≤ scale q := by
  exact rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
    (by exact_mod_cast h) (by norm_num)) (by norm_num)

/-- Raising to the eighth power recovers the ratio to the cutoff. -/
theorem scale_pow (p : ℕ) : scale p ^ 8 = (p : ℝ) / 262144 := by
  unfold scale
  rw [← rpow_mul_natCast (by positivity)]
  norm_num

private theorem cutoff_log : 12 ≤ log 262144 ∧ log 262144 ≤ 13 := by
  rw [show (262144 : ℝ) = 2 ^ 18 by norm_num, log_pow]
  push_cast
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

/-- Below 262144 the numerator is bounded by `4 / 3 + 14 / 4`. -/
theorem coefficient_short (hp : p < 262144) : coefficient p ≤ 4 / 3 + 14 / 4 := by
  rw [coefficient, smoothCap, ite_eq_left hp]
  by_cases he : p = 0
  · norm_num [he]
  have h := log_le_log (show 0 < (p : ℝ) by positivity)
    (show (p : ℝ) ≤ 262144 by exact_mod_cast hp.le)
  linarith only [h, cutoff_log.2]

private theorem envelope (L t : ℝ) (hl : 12 ≤ L) (ht : 1 ≤ t)
    (hu : L ≤ 13 + 8 * (t - 1)) :
    4 / 3 + (1 + L) / 8 * ((L + 5) / 4) ≤ 0.72 * L * t := by
  have h : 0 ≤ L * (13 + 8 * (t - 1) - L) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ t - 1 by linarith)]

/-- At and above 262144 the numerator is bounded by 0.72 times
the logarithm times the eighth root of the ratio to the cutoff. -/
theorem coefficient_long (hp : 262144 ≤ p) :
    coefficient p ≤ 0.72 * log p * scale p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have ht := one_le_scale hp
  have ht' : 0 < scale p := by linarith
  have h := congrArg log (scale_pow p)
  rw [log_pow, log_div hp'.ne' (by norm_num)] at h
  push_cast at h
  rw [coefficient, smoothCap, ite_eq_right hp.not_gt]
  apply envelope _ _ (cutoff_log.1.trans (log_le_log (by norm_num) (by exact_mod_cast hp))) ht
  linarith only [h, log_le_sub_one_of_pos ht', cutoff_log.2]

end MathlibExt.NumberTheory.EvenPseudoprimeSum
