/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Taylor

/-! Tests of the squared-step coefficient, including a negative step and a zero step. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example : quadraticCoeff (fun x => x.2 ^ 2) (0, 1) (2, 3) (-2) = 1 := by
  have hd : lineDeriv ℝ (fun x : ℝ × ℝ => x.2 ^ 2) (2, 3) (0, 1) = 6 := by
    change deriv (fun t : ℝ => (3 + t * 1) ^ 2) 0 = 6
    simp only [mul_one]
    exact (((hasDerivAt_id' (0 : ℝ)).const_add 3).pow 2).deriv.trans (by norm_num)
  norm_num [quadraticCoeff, hd]

example (x v : ℝ × ℝ) : quadraticCoeff (fun _ => 4) v x 0 = 0 := by
  simp [quadraticCoeff, lineDeriv]

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
