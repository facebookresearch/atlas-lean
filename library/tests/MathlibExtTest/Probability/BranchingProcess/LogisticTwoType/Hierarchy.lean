/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Hierarchy

/-! Test a negative upward coefficient with linear weights. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example : ∃ H : MomentSystem, ∀ n, H.up n = -1 := by
  refine ⟨⟨fun _ => 0, fun _ => -1, fun _ => 0, 4, by norm_num, ?_⟩, fun _ => rfl⟩
  intro n
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) n]

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
