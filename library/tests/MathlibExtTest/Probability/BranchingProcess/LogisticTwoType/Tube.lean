/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Tube

/-! Check the strict boundary and the fixed-time exit estimate. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example : (0, 0) ∉ tube 10 (1 / 2) := by norm_num [tube, densities]

example : (5, 0) ∉ tube 10 (1 / 2) := by norm_num [tube, densities]

example : (7, 3) ∈ tube 10 (1 / 100) := by norm_num [tube, densities]

example (R : Regime) :
    Tendsto (fun K => (R.inputs K).real (exitBy (R.rates K) K (tube K (1 / 4)) 3))
      atTop (𝓝 0) :=
  R.tendsto_exit (by norm_num) (by norm_num) (by norm_num)

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
