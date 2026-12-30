/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMoments.High.LogFourthDerivative

open MetaMathlibExt Finset Real
open Complex (I)

-- The largest permitted Q for t = M² at M = 128.
example {B : ℕ} (hb : B ≤ 256) :
    ‖∑ n ∈ Ico 128 B, (-1 : ℂ) ^ n * Complex.exp (-(log n : ℂ) * I * 16384)‖ ^ 2 * 4 ≤
      160000 * (128 : ℝ) ^ 2 * (1 + log 128) := by
  have h := norm_sum_alternating_log_sq (M := 128) (by decide) hb
    (by norm_num : (0 : ℝ) < 16384) (by norm_num) (by norm_num : (1 : ℝ) ≤ 4)
    (by norm_num) (by norm_num)
  push_cast at h
  exact h

-- The lower endpoint of the frequency range, where all first differences are small.
example {M : ℕ} (hm : 1 ≤ M) :
    ‖∑ n ∈ Ico M (2 * M), (-1 : ℂ) ^ n *
      Complex.exp (-(log n : ℂ) * I * Complex.ofReal ((M : ℝ) / 8))‖ ^ 2 ≤
        160000 * (M : ℝ) ^ 2 * (1 + log M) := by
  have h : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  simpa only [mul_one] using norm_sum_alternating_log_sq hm (B := 2 * M) le_rfl
    (by positivity : 0 < (M : ℝ) / 8) (by linarith) (Q := 1) le_rfl h
    (by rw [one_pow, mul_one]; linarith [le_self_pow₀ h (by decide : 4 ≠ 0)])
