/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.RudinShapiroBlocks
import Mathlib.Tactic.NormNum

/-! Regressions for the Rudin–Shapiro sign blocks and their correlation sums: both signs at the
start of the second half of a block, and the shifted recurrence of `blockSum_succ` at a nonzero
start. -/

open MathlibExt.Analysis.RudinShapiro

namespace RudinShapiroBlocksTest

-- The first blocks: `P_1 = (1, 1)` and `Q_1 = (1, -1)`.
example : signs 1 false 0 = 1 := by norm_num [signs]
example : signs 1 false 1 = 1 := by norm_num [signs]
example : signs 1 true 0 = 1 := by norm_num [signs]
example : signs 1 true 1 = -1 := by norm_num [signs]

-- At the start of the second half, `P_2` continues with `Q_1` and `Q_2` with `-Q_1`.
example : signs 2 false 2 = 1 := by norm_num [signs]
example : signs 2 true 2 = -1 := by norm_num [signs]

-- For `f n = n` and start `3`, the pair `(P_0(3), Q_0(3)) = (3, 3)` becomes
-- `(P_1(3), Q_1(3)) = (3 + 4, 3 - 4) = (7, -1)`: the second half reads `f` from `3 + 2 ^ 0`.
example : blockSum 0 false (fun n => (n : ℝ)) 3 = 3 := by
  norm_num [blockSum, signs]
example : blockSum 0 true (fun n => (n : ℝ)) 3 = 3 := by
  norm_num [blockSum, signs]
example : blockSum 1 false (fun n => (n : ℝ)) 3 = 7 := by
  norm_num [blockSum, signs, Finset.sum_range_succ]
example : blockSum 1 true (fun n => (n : ℝ)) 3 = -1 := by
  norm_num [blockSum, signs, Finset.sum_range_succ]

-- The energy doubles for the shifted inputs: `7 ^ 2 + (-1) ^ 2 = 2 * (3 ^ 2 + 4 ^ 2)`.
example :
    blockSum 1 false (fun n => (n : ℝ)) 3 ^ 2 + blockSum 1 true (fun n => (n : ℝ)) 3 ^ 2 =
      2 * (blockSum 0 false (fun n => (n : ℝ)) 3 ^ 2 +
        blockSum 0 true (fun n => (n : ℝ)) (3 + 2 ^ 0) ^ 2) := by
  norm_num [blockSum, signs, Finset.sum_range_succ]

end RudinShapiroBlocksTest
