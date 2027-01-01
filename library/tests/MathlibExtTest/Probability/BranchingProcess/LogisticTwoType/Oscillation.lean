/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Oscillation

/-! Check measurability and absence of a positive deviation on a singleton. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example (R : Regime) (K : ℕ) :
    MeasurableSet (R.crossing K 1 (1 / 20) (Set.Icc 1 2)) :=
  R.measurableSet_crossing ..

example (R : Regime) (K : ℕ) (s : ℝ) :
    R.crossing K s 1 (Set.Icc s s) = ∅ := by
  ext ω
  simp [Regime.crossing]

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
