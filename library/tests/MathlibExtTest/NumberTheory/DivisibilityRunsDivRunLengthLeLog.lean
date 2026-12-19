/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisibilityRunsDivRunLengthLeLog
import Mathlib.Tactic.NormNum

/-!
# Tests for logarithmic divisibility run lengths

The tuples used below have nonzero initial pairs and triples and runs of length five.
They include positive and negative boundary values and a zero Tribonacci initial term.
-/

open MetaMathlibExt

example : IsDivRunUpTo 1 1 1 0 2 5 := by decide +kernel

example : IsDivRunUpTo (-1) (-1) (-1) 0 (-2) 5 := by decide +kernel

example : ∃ C : ℝ, 0 < C ∧ (5 : ℝ) ≤ C * Real.log 2 ∧
    (0 : ℝ) ≤ C * Real.log 2 := by
  obtain ⟨C, hC, hbound⟩ := divRun_length_le_log
  refine ⟨C, hC, ?_, ?_⟩
  · simpa using hbound 2 (by norm_num) 1 1 1 0 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) 5
      (by decide +kernel)
  · simpa using hbound 2 (by norm_num) (-1) (-1) (-1) 0 (-2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) 0
      (isDivRunUpTo_zero _ _ _ _ _)

example : ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2 ≤ B →
    (5 : ℝ) ≤ C * Real.log B := by
  obtain ⟨C, hC, hbound⟩ := divRun_length_le_log
  refine ⟨C, hC, fun B hB => ?_⟩
  have hBz : (2 : ℤ) ≤ B := by exact_mod_cast hB
  apply hbound B hB (-1) (-1) (-1) 0 (-2)
      (by constructor <;> omega) (by constructor <;> omega)
      (by constructor <;> omega) (by constructor <;> omega) (by constructor <;> omega)
      (by decide) (by decide) 5
  decide +kernel
