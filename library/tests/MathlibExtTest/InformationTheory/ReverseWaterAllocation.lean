/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ReverseWaterAllocation

open InformationTheory Real Finset

-- One unit-variance coordinate saturates; the other receives the remaining two units.
example : ∃ t : ℝ, t = 2 ∧ (∑ i : Bool, min (if i then (1 : ℝ) else 4) t) = 3 := by
  obtain ⟨t, _, sum, _⟩ := reverse_water_allocation (fun i : Bool => if i then (1 : ℝ) else 4)
    (by intro i; cases i <;> norm_num) 3 (by norm_num) (by norm_num)
  refine ⟨t, ?_, sum⟩; simp at sum
  rcases le_total t 1 with h|h
  · rw [min_eq_right h, min_eq_right (by linarith : t ≤ 4)] at sum; linarith
  · rw [min_eq_left h] at sum; rcases le_total t 4 with k|k
    · rw [min_eq_right k] at sum; linarith
    · rw [min_eq_left k] at sum; linarith
