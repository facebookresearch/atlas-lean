/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionMexAsymptotic

open MetaMathlibExt Filter Topology
open scoped Real

-- The denominator of the comparison function vanishes at zero, but not eventually.
example : Tendsto (fun n : ℕ => (sigmaMexOverpartition 1 n : ℝ) /
    (Real.exp (π * √n) / (8 * (n : ℝ) ^ ((3 : ℝ) / 4)))) atTop (𝓝 1) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp sigmaMexOverpartition_asymptotic
  filter_upwards [eventually_gt_atTop 0] with n hn
  positivity

-- The empty overpartition still contributes one to the sum.
example : sigmaMexOverpartition 1 0 = 1 := by
  rw [← sigmaMexOverpartition_eq_sum_shifted_count 0 1 le_rfl]
  rw [Finset.sum_filter, Finset.sum_range_one]
  simp [overpartitionCount_zero]
