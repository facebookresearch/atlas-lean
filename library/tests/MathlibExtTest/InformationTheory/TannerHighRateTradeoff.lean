/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TannerHighRateTradeoff

open InformationTheory.TannerHighRate Real Filter Topology Set

-- At x=1/16 and λ/d=1/64, the deduction spends one quarter of the ideal square, not one half.
-- Every other component distance on the increasing branch satisfying this rate budget
-- has ideal square at most 1/256.
example : let τ := budget (1 / 16)
    inner τ = 1 / 16 ∧ design τ (1 / 64) = 3 / 1024 ∧
      ∀ z ∈ Icc (0 : ℝ) (1 / 2), budget z ≤ τ → z ^ 2 ≤ 1 / 256 := by
  intro τ
  obtain ⟨ht, hx⟩ := inner_budget (z := 1 / 16) (by constructor <;> norm_num)
  refine ⟨hx, ?_, fun z hz hb ↦ ?_⟩
  · dsimp [design, τ]; rw [hx]; norm_num
  · have h := (inner_spec ht).2.2.2 z hz hb
    rw [hx] at h; norm_num at h; exact h

-- Half-square tolerance is sharp for the design expression; doubling that tolerance
-- to λ/d=x removes the entire guarantee. This is not a claim about an actual graph.
example : design (budget (1 / 16)) (1 / 32) = 1 / 512 ∧
    design (budget (1 / 16)) (1 / 16) = 0 := by
  have hx := (inner_budget (z := 1 / 16) (by constructor <;> norm_num)).2
  norm_num [design, hx]

-- The positive-distance inverse is unique; a purported larger z cannot keep the same budget.
example {z : ℝ} (hz : z ∈ Icc 0 (1 / 2)) (h : budget z = budget (1 / 16)) : z = 1 / 16 := by
  obtain ⟨ht, hx⟩ := inner_budget (z := 1 / 16) (by constructor <;> norm_num)
  exact ((inner_spec ht).2.2.1 z hz h).trans hx
