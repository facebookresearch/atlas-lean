/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CappedRunMeanRate

open InformationTheory.CappedRuns Filter
open scoped Topology

-- At the exercise's bias the two per-symbol chunk rates use 1/128 and 127/128.
example := by
  have h := capped_run_mean_rate (p := 1/128) (by norm_num) (by norm_num)
  rw [show (1:ℝ) - 1/128 = 127/128 by norm_num] at h
  exact h
