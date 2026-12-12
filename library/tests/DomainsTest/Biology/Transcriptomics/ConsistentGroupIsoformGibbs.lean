/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Transcriptomics.ConsistentGroupIsoformGibbs

/-! # Tests for the ergodic averages of the MSIQ estimate -/

open WantedExt.Biology.ConsistentGroupIsoformWanted Cslib.MachineLearning.Bayesian

-- With two isoforms, unit Dirichlet parameters and no reads, the pooled estimate is `1 / 2`.
example (s : State 1 1 (fun _ ↦ 0)) :
    pooledEstimate (fun _ ↦ (1 : ℝ)) s 0 = 1 / 2 := by
  simp [pooledEstimate, pooledCount, pooledSize, counts]

-- One read of isoform `0` in a consistent sample moves the estimate to `(1 + 1) / (2 + 1)`.
example : pooledEstimate (fun _ ↦ (1 : ℝ))
    ((0, fun _ ↦ true, fun _ ↦ 0) : State 1 1 (fun _ ↦ 1)) 0 = 2 / 3 := by
  norm_num [pooledEstimate, pooledCount, pooledSize, counts]

-- The same read does not count when its sample is outside the consistent group.
example : pooledEstimate (fun _ ↦ (1 : ℝ))
    ((0, fun _ ↦ false, fun _ ↦ 0) : State 1 1 (fun _ ↦ 1)) 0 = 1 / 2 := by
  norm_num [pooledEstimate, pooledCount, pooledSize, counts]
