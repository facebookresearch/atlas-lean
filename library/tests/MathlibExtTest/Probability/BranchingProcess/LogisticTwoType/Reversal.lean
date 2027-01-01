/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Reversal

/-! Reflection switches the mutation drift at the left endpoint. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example (m sp sm vp vm θp θm : ℝ) :
    gillespieWrightFisherGenerator m sp sm vp vm θp θm (fun w => 1 - w) 0 = -θp := by
  change gillespieWrightFisherGenerator m sp sm vp vm θp θm (fun w => id (1 - w)) 0 = -θp
  rw [generator_reflection (f := id)]
  simp [gillespieWrightFisherGenerator]

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
