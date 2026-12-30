/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauDiskGrowth

open Complex Filter MetaMathlibExt

-- At the smallest scale this specializes to a fixed power of the height.
example (F : SelbergClassFunction) (k : ℕ) (B : ℝ) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ‖iteratedDeriv k F.toFun (B + t * I)‖ ≤ t ^ C := by
  obtain ⟨C, -, h⟩ := F.exists_norm_iteratedDeriv_sub_le_on_disk k 0 B zero_lt_one
  refine ⟨C, ?_⟩
  filter_upwards [h, eventually_ge_atTop (100 : ℝ)] with t ht ht'
  simpa [Real.rpow_def_of_pos (by linarith : 0 < t), mul_comm C] using
    ht 1 le_rfl (by linarith) _ (Metric.mem_closedBall_self (by norm_num))
