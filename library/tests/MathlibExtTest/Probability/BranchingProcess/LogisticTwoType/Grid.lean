/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Grid

/-! Check left endpoints, terminal value, and the zero-cell-index reconstruction. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example : gridTime 6 2 1 = 2 := by norm_num [gridTime, mesh]

example (z : Fin 3 → ℝ) : gridPath 6 2 z ⟨6, by norm_num⟩ = z 2 := by
  rw [gridPath_apply]
  congr 1
  apply Fin.ext
  exact Nat.findGreatest_eq (P := fun j => j * mesh 6 2 ≤ 6) (by norm_num [mesh])

example (z : Fin 1 → ℝ) (t : Set.Icc (0 : ℝ) 1) : gridPath 1 0 z t = z 0 :=
  (gridPath_apply _ _ t).trans (congrArg z (Subsingleton.elim _ _))

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
