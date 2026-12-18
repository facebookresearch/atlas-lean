/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.CharacteristicLength

@[expose] public section

open AgeDependentBranching

example : characteristicLength (fun x ↦ Real.exp (-2 * x)) 3 10 = 6 := by
  rw [characteristicLength_exponential (β := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ rfl)]
  norm_num

example (t : ℝ) (ht : 0 < t) : characteristicLength (fun _ ↦ 1) 2 t = t := by
  rw [characteristicLength_exponential (β := 0) (by norm_num) le_rfl ht (by simp)]
  ring
