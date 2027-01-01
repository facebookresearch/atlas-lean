/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Moments

/-! For binary replacement at rate one, the mean and net second moment are both one. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example : OffspringScaling (fun _ => Measure.dirac 2) 1 0 1 := by
  constructor
  · norm_num [offspringMean]
  · norm_num [offspringSecondMoment]
  · refine ⟨1, zero_lt_one, 8, fun _ => ?_⟩
    rw [lintegral_dirac' _ Measurable.of_discrete,
      show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    norm_num

example (μ : Measure ℕ) [IsFiniteMeasure μ] (K : ℝ) (x d : ℝ × ℝ) :
    offspringCorrection μ K (fun _ => 3) d x = 0 := by
  simp [offspringCorrection, lineDeriv]

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
