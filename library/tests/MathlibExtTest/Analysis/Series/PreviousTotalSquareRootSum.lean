/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.PreviousTotalSquareRootSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Tests for the square-root bound for increments weighted by previous totals -/

open Finset

-- With no increments the sum is empty and the final total is cut off at `1`.
example (z : ℕ → ℝ) :
    (∑ k ∈ range 0, z k / √(max 1 (∑ i ∈ range k, z i))) = 0 ∧
      (√2 + 1) * √(max 1 (∑ i ∈ range 0, z i)) = √2 + 1 := by
  simp

-- Below the cutoff every denominator is `1`: increments `1/2, 1/4` give the sum `3/4`, and the
-- final total `3/4` is cut off at `1`.
example :
    let z : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 2 else 1 / 4
    (∑ k ∈ range 2, z k / √(max 1 (∑ i ∈ range k, z i))) = 3 / 4 ∧
      max 1 (∑ i ∈ range 2, z i) = 1 := by
  norm_num [sum_range_succ, max_def]

-- Increments `1, 1, 2` each equal the total before them (cut off at `1`): the totals before them
-- are `1, 1, 2` and the final total is `4`, so the sum is `2 + 2 / √2` and the bound `2 (√2 + 1)`.
example :
    let z : ℕ → ℝ := fun k ↦ if k = 2 then 2 else 1
    (∑ k ∈ range 3, z k / √(max 1 (∑ i ∈ range k, z i))) = 2 + 2 / √2 ∧
      (√2 + 1) * √(max 1 (∑ i ∈ range 3, z i)) = 2 * (√2 + 1) := by
  norm_num [sum_range_succ, max_def]
  ring

-- The theorem applies to these increments.
example :
    let z : ℕ → ℝ := fun k ↦ if k = 2 then 2 else 1
    (∑ k ∈ range 3, z k / √(max 1 (∑ i ∈ range k, z i))) ≤
      (√2 + 1) * √(max 1 (∑ i ∈ range 3, z i)) := by
  intro z
  refine Real.sum_div_sqrt_max_one_partialSum_le z 3 fun k hk ↦ ?_
  interval_cases k <;> norm_num [z, sum_range_succ, max_def]

-- The hypothesis `z k ≤ Z_k` is needed: one increment `100` above the starting total `1` gives the
-- sum `100`, more than `(√2 + 1) √100 < 30`.
example :
    let z : ℕ → ℝ := fun _ ↦ 100
    (√2 + 1) * √(max 1 (∑ i ∈ range 1, z i)) <
      ∑ k ∈ range 1, z k / √(max 1 (∑ i ∈ range k, z i)) := by
  have h2 : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h100 : √(100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [sum_range_succ, max_def, h100]
  linarith
