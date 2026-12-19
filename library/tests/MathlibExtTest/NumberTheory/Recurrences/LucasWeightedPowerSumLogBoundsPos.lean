/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Recurrences.LucasBinomialSum
import MathlibExt.NumberTheory.Recurrences.LucasWeightedPowerSumLogBoundsPos

/-! # Tests for logarithmic bounds for weighted Lucas power sums with positive second parameter -/

open MetaMathlibExt
open scoped BigOperators

private def params : LucasSequenceParams where
  p := 3
  q := 2
  q_ne_zero := by decide

private theorem u₁ : lucasU params 1 = 1 := by
  rw [lucasU_eq_sum_choose params (r := 1) (by decide)]
  norm_num

private theorem u₂ : lucasU params 2 = 3 := by
  rw [lucasU_eq_sum_choose params (r := 2) (by decide)]
  norm_num [params]

private theorem u₃ : lucasU params 3 = 7 := by
  rw [lucasU_add_two params 1, u₂, u₁]
  norm_num [params]

private theorem u₄ : lucasU params 4 = 15 := by
  rw [lucasU_add_two params 2, u₃, u₂]
  norm_num [params]

private theorem u₅ : lucasU params 5 = 31 := by
  rw [lucasU_add_two params 3, u₄, u₃]
  norm_num [params]

-- At k = 2, 1 + 2 * 3 = 7. The lower bound at α = 2 and √D = 1 reduces to 3 < 2².
example : Real.logb 2 3 < 2 := by
  have h := Real.logb_lt_logb (one_lt_two : (1 : ℝ) < 2) (show (0 : ℝ) < 3 by norm_num)
    (show (3 : ℝ) < 2 ^ 2 by norm_num)
  simpa [Real.logb_pow, Real.logb_self_eq_one (one_lt_two : (1 : ℝ) < 2)] using h

-- At k = 5, the two bounds reduce to 5 * 3 < 2⁷ and 3⁵ < 5 * 2⁶, respectively.
example : Real.logb 2 5 + Real.logb 2 3 + 3 < 10 ∧
    5 * Real.logb 2 3 < Real.logb 2 5 + 6 := by
  constructor
  · have h := Real.logb_lt_logb (one_lt_two : (1 : ℝ) < 2) (show (0 : ℝ) < 5 * 3 by norm_num)
      (show (5 : ℝ) * 3 < 2 ^ 7 by norm_num)
    rw [Real.logb_mul (by norm_num) (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one (one_lt_two : (1 : ℝ) < 2), mul_one] at h
    norm_num at h
    linarith only [h]
  · have h := Real.logb_lt_logb (one_lt_two : (1 : ℝ) < 2) (show (0 : ℝ) < 3 ^ 5 by norm_num)
      (show (3 : ℝ) ^ 5 < 5 * 2 ^ 6 by norm_num)
    rw [Real.logb_pow, Real.logb_mul (by norm_num) (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one (one_lt_two : (1 : ℝ) < 2), mul_one] at h
    exact h

-- The first conclusion applies already at the two-term solution.
example : Real.logb 2 3 < 2 := by
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hsol : ∑ j ∈ Finset.Icc (1 : ℕ) 2, (j : ℤ) * lucasU params j ^ 1 = lucasU params 3 ^ 1 := by
    norm_num [hIcc, Finset.sum_insert, u₁, u₂, u₃]
  have h := (weighted_power_sum_log_bounds_of_pos params (n := 3) (p := 1) (q := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hsol).1 (by decide)
  norm_num [params, Real.logb_self_eq_one (one_lt_two : (1 : ℝ) < 2)] at h
  linarith only [h]

-- Both conclusions apply at the five-term solution 1 + 6 + 21 + 60 + 155 = 3⁵.
example : Real.logb 2 5 + Real.logb 2 3 + 3 < 10 ∧
    5 * Real.logb 2 3 < Real.logb 2 5 + 6 := by
  have hIcc : Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} := by decide
  have hsol : ∑ j ∈ Finset.Icc (1 : ℕ) 5, (j : ℤ) * lucasU params j ^ 1 = lucasU params 2 ^ 5 := by
    norm_num [hIcc, Finset.sum_insert, u₁, u₂, u₃, u₄, u₅]
  obtain ⟨hl, hu⟩ := weighted_power_sum_log_bounds_of_pos params (n := 2) (p := 1) (q := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hsol
  have h₁ := hl (by decide)
  have h₂ := hu (by decide)
  norm_num [params] at h₁ h₂
  exact ⟨h₁, h₂⟩
