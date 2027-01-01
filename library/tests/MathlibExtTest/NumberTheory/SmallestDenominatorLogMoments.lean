/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmallestDenominatorLogMoments

/-!
# Boundary cases for the log moments of smallest denominators

The approximation window is open, so the window of width one around one half contains no integer.
The limiting density is integrated over the whole line, so the zeroth moment is one.
-/

open Filter Topology MeasureTheory MetaMathlibExt

example : ¬smallestDenominator (1 / 2) 1 ≤ 1 := by
  rw [smallestDenominator_le_iff _ one_pos]
  rintro ⟨q, hq, hq0, p, hp⟩
  obtain rfl : q = 1 := by omega
  rw [Nat.cast_one, div_one, abs_lt] at hp
  have h0 : 0 < p := by exact_mod_cast (by linarith [hp.2] : (0 : ℝ) < p)
  have h1 : p < 1 := by exact_mod_cast (by linarith [hp.1] : (p : ℝ) < 1)
  omega

example : smallestDenominator (1 / 2) 1 ≤ 2 :=
  (smallestDenominator_le_iff _ one_pos 2).2 ⟨2, le_rfl, two_pos, 1, by norm_num⟩

example (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun δ => ∫ x in Set.Icc a b,
      (Real.log (smallestDenominator x δ) + Real.log δ / 2) ^ 0) (𝓝[>] 0) (𝓝 (b - a)) := by
  simpa only [pow_zero, one_mul, integral_logSmallestDenominatorDensity] using
    tendsto_integral_log_smallestDenominator_pow a b ha hab hb 0

example : Tendsto (fun δ => ∫ x in Set.Icc (0 : ℝ) 1,
      (Real.log (smallestDenominator x δ) + Real.log δ / 2)) (𝓝[>] 0)
    (𝓝 (∫ s, s * logSmallestDenominatorDensity s)) := by
  simpa using tendsto_integral_log_smallestDenominator_pow 0 1 le_rfl zero_le_one le_rfl 1

-- The interval has length one half, so the limit is one half of the full moment.
example (n : ℕ) : Tendsto (fun δ => ∫ x in Set.Icc (1 / 4 : ℝ) (3 / 4),
      (Real.log (smallestDenominator x δ) + Real.log δ / 2) ^ n) (𝓝[>] 0)
    (𝓝 ((∫ s, s ^ n * logSmallestDenominatorDensity s) * (1 / 2))) := by
  have h := tendsto_integral_log_smallestDenominator_pow (1 / 4) (3 / 4)
    (by norm_num) (by norm_num) (by norm_num) n
  rwa [show (3 / 4 - 1 / 4 : ℝ) = 1 / 2 by norm_num] at h
