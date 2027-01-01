/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.SizeDependentSplittingLinearLimitPosAndAtomless

/-!
# Tests for positivity and atomlessness of the linear replication limit
-/

open MeasureTheory
open MathlibExt.Probability.SizeDependentSplitting
open WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted

example :
    ∃ μ : Measure (ℕ × ℕ → ℝ), IsProbabilityMeasure μ ∧
      (∀ᵐ ω ∂μ, 0 < linearLimit (1 / 2) (fun n j ω => ω (n, j)) 2 ω) ∧
      ∀ x : ℝ, μ {ω | linearLimit (1 / 2) (fun n j ω => ω (n, j)) 2 ω = x} = 0 := by
  obtain ⟨μ, hμ, hU⟩ := exists_isUniformArray
  let _ : IsProbabilityMeasure μ := hμ
  have h := linearLimit_pos_and_atomless hU (v := 1 / 2) (z₀ := 2)
    (by norm_num) (by norm_num) (by decide)
  exact ⟨μ, hμ, h.1, h.2 (by norm_num)⟩

example :
    ∃ μ : Measure (ℕ × ℕ → ℝ), IsProbabilityMeasure μ ∧
      ∀ᵐ ω ∂μ, 0 < linearLimit 1 (fun n j ω => ω (n, j)) 3 ω := by
  obtain ⟨μ, hμ, hU⟩ := exists_isUniformArray
  let _ : IsProbabilityMeasure μ := hμ
  exact ⟨μ, hμ, (linearLimit_pos_and_atomless hU (v := 1) (z₀ := 3)
    zero_lt_one le_rfl (by decide)).1⟩
