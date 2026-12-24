/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.QMAErrorReduction

/-! Regression tests for QMA error reduction by parallel repetition. -/

open MetaMathlibExt.Complexity.KeyTheorems.QMAErrorReduction

-- For `p = 0` and `q = 1` the count `⌈2 ln 2⌉` is at most `2 q² (p + 1) = 2`.
example : parallelRepetitionCount 0 1 5 ≤ 2 := by
  simpa using parallelRepetitionCount_le 0 1 5

example : 0 < parallelRepetitionCount 0 1 5 :=
  parallelRepetitionCount_pos 0 1 5 (by simp)

-- The threshold for `k = 4` copies and `c = 3/4`, `s = 1/4` is strictly above `2`.
example : parallelRepetitionThreshold (fun _ => 3 / 4) (fun _ => 1 / 4) 4 0 = 3 := by
  unfold parallelRepetitionThreshold
  norm_num
