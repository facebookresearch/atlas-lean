/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Terminal

open Finset ProbabilityTheory.SizeDependentBranching.Splitting
open scoped ENNReal

-- With a positive sample size an all-zero mass vector gives no weight.
example (X : Fin 2 → Finset (List ℕ))
    (γ : Fin 2 → Finpartition (univ : Finset (Fin 2))) :
    normalizedWeight X γ (fun _ ↦ 0) = 0 := by
  classical
  simp [normalizedWeight, ProbabilityTheory.SizeDependentBranching.treeWeight]
