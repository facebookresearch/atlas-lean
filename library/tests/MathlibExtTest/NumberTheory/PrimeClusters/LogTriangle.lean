/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClusters.LogTriangle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.NumberTheory.PrimeClusters

example : triangle 16 4 = 0 := triangle_eq_zero (by norm_num) (Or.inl (by norm_num))

example : triangle 16 16 = 0 := triangle_eq_zero (by norm_num) (Or.inr (by norm_num))

example : triangle 16 8 = Real.log 2 := by
  have h := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  norm_num [triangle, logWeight]
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_pow, Real.log_pow]
  norm_num
  simp only [max_def]
  split_ifs <;> linarith
