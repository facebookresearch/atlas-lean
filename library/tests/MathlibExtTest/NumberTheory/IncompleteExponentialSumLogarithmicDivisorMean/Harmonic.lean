/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IncompleteExponentialSumLogarithmicDivisorMean.Harmonic

open MetaMathlibExt.LogarithmicDivisorMean Real Finset Filter

-- At the first index the correction vanishes, bounding the limiting constant.
example : ∃ g ∈ Set.Icc (-1 / 5 : ℝ) 0,
    Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, log k / k) - log n ^ 2 / 2) atTop (nhds g) := by
  obtain ⟨g, hg, h⟩ := exists_log_sum_remainder
  have h₁ := h 1 le_rfl
  norm_num [Set.mem_Icc] at h₁
  exact ⟨g, ⟨by linarith, by linarith⟩, hg⟩
