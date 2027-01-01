/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MovingSofa.FiveTurnBound.IntervalMatching
import Mathlib.Tactic.Linarith

/-! # The five comparisons at a common vertex -/

namespace MovingSofa.FiveTurnBound

-- A V-shaped lower graph dominates the slopes in all five comparisons.
example (l r : ℝ) (h : l ≤ r) : (∫ t in l..r, 1 - 4 * |t|) ≤ 237 / 100 := by
  have aux (q : ℚ × ℚ) (hq : 0 ≤ q.1 ∧ q.1 ≤ 4 ∧ 1 ≤ q.2)
      (t d : ℝ) (ht : d ≤ |t|) : 1 - 4 * |t| ≤ q.2 - q.1 * d := by
    have h₁ : (0 : ℝ) ≤ q.1 := by exact_mod_cast hq.1
    have h₂ : (q.1 : ℝ) ≤ 4 := by exact_mod_cast hq.2.1
    have h₃ : (1 : ℝ) ≤ q.2 := by exact_mod_cast hq.2.2
    linarith [mul_le_mul_of_nonneg_left ht h₁, mul_le_mul_of_nonneg_right h₂ (abs_nonneg t)]
  refine integral_le_of_five_corners (fun t => 4 * |t|) (fun _ => 1)
    (continuous_const.mul continuous_id.abs) continuous_const
    (fun t => mul_nonneg (by norm_num) (abs_nonneg t)) (fun _ => le_rfl) (fun _ => 0)
    ?_ ?_ l r h
  · intro i t d ht
    have hr : ∀ j, 0 ≤ (rising j).1 ∧ (rising j).1 ≤ 4 ∧ 1 ≤ (rising j).2 := by decide +kernel
    exact aux _ (hr i.succ) _ _ ((le_add_of_nonneg_left ht).trans (le_abs_self _))
  · intro i t d ht
    have hl : ∀ j, 0 ≤ (falling j).1 ∧ (falling j).1 ≤ 4 ∧ 1 ≤ (falling j).2 := by decide +kernel
    exact aux _ (hl i.castSucc) _ _
      (le_trans (show d ≤ -(t - d) by change t ≤ 0 at ht; linarith) (neg_le_abs _))

end MovingSofa.FiveTurnBound
