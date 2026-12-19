/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.PairwiseCompetition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Domains.Biology.PopulationGenetics.PairwiseCompetition

-- Starting at ratio 3, two doublings give ratio 12. Check the log identity independently.
example : Real.log 12 = Real.log 3 + Real.log 2 * 2 := by
  rw [show (12 : ℝ) = 3 * 2 ^ (2 : ℕ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  ring

-- A non-unit initial ratio checks that the slope uses the fold change, not the final ratio.
example : Real.log ((12 : ℝ) / 3) / 2 = Real.log 2 := by
  rw [show (12 : ℝ) / 3 = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  ring

-- Check both conclusions through the public theorem for the same positive trajectory.
example : Real.log 12 = Real.log 3 + Real.log 2 * 2 ∧
    Real.log 2 = Real.log ((12 : ℝ) / 3) / 2 := by
  obtain ⟨hline, hslope⟩ := selection_coefficient_pairwise_competition
    (fun t ↦ 3 * (2 : ℝ) ^ t) (fun _ ↦ 1) 2 1 (Real.log 2)
    (fun _ ↦ by positivity) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
    (by rw [div_one, Real.exp_log (by norm_num)])
    (fun t ↦ by simp only [div_one, pow_succ]; ring) 2
  have hfinal : (3 : ℝ) * 2 ^ (2 : ℕ) = 12 := by norm_num
  refine ⟨?_, ?_⟩
  · simpa only [div_one, pow_zero, mul_one, hfinal, Nat.cast_ofNat] using hline
  · simpa only [div_one, pow_zero, mul_one, hfinal, Nat.cast_ofNat] using hslope (by decide)
