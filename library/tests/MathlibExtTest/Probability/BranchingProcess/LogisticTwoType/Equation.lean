/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Equation

/-! Check the zeroth power bound with a single observation. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example {R : Regime} (X : Realization R) (G : BoundedContinuousFunction (Unit → ℝ) ℝ) :
    |X.weighted (fun _ : Unit => 0) G (fun _ => 1) 2| ≤ ‖G‖ := by
  simpa using X.power_bound (fun _ : Unit => 0) G (a := id) (fun _ h => h) 0 2

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
