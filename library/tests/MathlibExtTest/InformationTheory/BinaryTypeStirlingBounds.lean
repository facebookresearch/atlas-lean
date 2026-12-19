/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BinaryTypeStirlingBounds

open InformationTheory Real

-- At length two and weight one the lower bound is exact.
example : exp (2*binEntropy (1/2))/√4 = ((2:ℕ).choose 1:ℝ) := by
  have h := (binary_type_stirling_bounds 1 1 (by decide) (by decide)).1
  have ent : binEntropy (1/2)=log 2 := by simpa only [one_div] using binEntropy_two_inv
  have rt : √(4:ℝ)=2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤4),sqrt_nonneg (4:ℝ)]
  apply le_antisymm
  · convert h using 1; norm_num
  · rw [ent,two_mul,exp_add,exp_log (by norm_num : (0:ℝ)<2),rt];norm_num
