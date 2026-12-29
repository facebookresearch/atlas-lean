/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Partitions

open Finset ProbabilityTheory.SizeDependentBranching.Splitting
open scoped ENNReal

-- With no subdivisions, even zero weight on unused labels leaves unit mass.
example : score {[]} (fun _ : Fin 1 ↦ {[]})
    (fun _ ↦ (⊤ : Finpartition (univ : Finset (Fin 3)))) 0 = 1 :=
  score_root (by decide) _
