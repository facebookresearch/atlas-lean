/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.SmoothTail
import Mathlib.Tactic

open Finset Real MathlibExt.NumberTheory.GapCover

-- At the smallest possible smoothness bound the reciprocal sum is empty.
example {y : ℕ} (hy : 0 < y) (h : 100 ≤ log y) :
    ((Nat.smoothNumbersUpTo y 2).card : ℝ) ≤ y / exp 1 ^ 10 := by
  have ht : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  apply smooth_tail (z := 1) (s := 1 / 2) hy (by decide) (by norm_num) (by norm_num) ht
  · simp [primeExp]
  · simp
  · rw [log_exp]
    linarith
