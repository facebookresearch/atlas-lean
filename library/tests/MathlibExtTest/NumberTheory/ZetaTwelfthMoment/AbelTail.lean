/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.AbelTail

open Finset MetaMathlibExt.ZetaTwelfthMoment

-- A noncritical real part at the endpoint of the height restriction.
example : ∃ K : ℝ, ∀ N : ℕ,
    ‖∑ j ∈ range N, ((1 - cutoff (((1 + j : ℕ) : ℝ) / 32)) *
      ((1 + j : ℕ) : ℝ) ^ (-(5 / 8 : ℝ))) • oscillation 1 (1 + j)‖ ≤ K := by
  obtain ⟨K, _, h⟩ := alternating_tail
  refine ⟨K, fun N ↦ ?_⟩
  simpa using h (5 / 8) 1 1 1 N (by norm_num) le_rfl zero_le_one (by simp) (by simp)
