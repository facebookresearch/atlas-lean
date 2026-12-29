/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HeightOneMultipleZetaHyperharmonicSeries

/-!
# Tests for the hyperharmonic zeta series

The examples test `r = 0` with `0 < s.re` and the complex case `r = 2i`, `s = 1 + 2i`.
-/

open MetaMathlibExt Complex

-- At order zero the depth series has only its constant term.
example {s : ℂ} (hs : 0 < s.re) :
    (∑' m : ℕ, generalizedHyperharmonic (m + 1) 1 0 * ((m : ℂ) + 1) ^ (-s)) =
      heightOneMultipleZeta (s + 1) 0 := by
  have h := hasSum_succ_mul_heightOneMultipleZeta_mul_pow (r := 0) hs
    (by simpa using hs.trans_le (re_le_norm s)) hs
  rw [← h.tsum_eq, tsum_eq_single 0]
  · simp
  · intro j hj
    simp [zero_pow hj]

-- Here |r| = 2 exceeds Re s = 1, so the smaller absolute-interchange disk would not suffice.
example : HasSum (fun j : ℕ => ((j : ℂ) + 1) * heightOneMultipleZeta (2 + 2 * I) j *
    (2 * I) ^ j) (∑' m : ℕ, generalizedHyperharmonic (m + 1) 1 (2 * I) *
      ((m : ℂ) + 1) ^ (-(1 + 2 * I))) := by
  have hr : ‖2 * I‖ < ‖1 + 2 * I‖ := by
    have h : ‖1 + 2 * I‖ ^ 2 = 5 := by norm_num [Complex.sq_norm, Complex.normSq_apply]
    norm_num [norm_mul]
    nlinarith [norm_nonneg (1 + 2 * I)]
  simpa only [show 1 + 2 * I + 1 = 2 + 2 * I by ring] using
    hasSum_succ_mul_heightOneMultipleZeta_mul_pow (s := 1 + 2 * I) (by norm_num) hr (by norm_num)
