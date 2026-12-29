/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Families

open ProbabilityTheory.SizeDependentBranching

example : descendantCount [2] {[2, 1], [2, 2], [3]} = 2 := by decide

example (Z : Finset (List ℕ)) : descendantCount [] Z = Z.card := by
  rw [descendantCount, Finset.filter_true_of_mem (fun _ _ ↦ List.nil_prefix)]
