/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletionMemNP

/-! # Tests for the unit robot flow shop certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletion

open MetaMathlibExt.BitstringEncoding (bitEncode delimit)

example : robotFlowShopUnitReleaseTotalCompletionDec ∈ Cslib.Complexity.NP :=
  robotFlowShopUnitReleaseTotalCompletion_mem_NP

-- No jobs require no time; missing the outer delimiter is not the empty instance.
example : verify (bitEncode (([], 0) : Instance), []) = true := by decide
example : verify ([], []) = false := by decide

-- A missing row and an incomplete frame both fail, even at a generous bound.
example : verify (bitEncode (([(0, 0)], 9) : Instance), []) = false := by decide
example : verify (bitEncode (([], 9) : Instance), [true]) = false := by decide

-- A noncanonical bound payload still decodes: `[false]` represents two.
example : verify (delimit (bitEncode ([(0, 0)] : List (ℕ × ℕ))) ++ [false],
    frames [writeRow ⟨0, 1, 1, 1, 2⟩]) = true := by decide

-- Two identical jobs may touch at a robot handover. The bound is attained exactly.
example : verify (bitEncode (([(0, 2), (0, 2)], 10) : Instance),
    frames [writeRow ⟨0, 1, 3, 3, 4⟩, writeRow ⟨1, 3, 5, 5, 10⟩]) = true := by decide

-- Repeating a row cannot use the diagonal exception to bypass the machine checks.
example : verify (bitEncode (([(0, 2), (0, 2)], 10) : Instance),
    frames [writeRow ⟨0, 1, 3, 3, 4⟩, writeRow ⟨0, 1, 3, 3, 4⟩]) = false := by decide

-- Even a zero-duration transport cannot occur strictly inside another transport.
example : verify (bitEncode (([(0, 2), (0, 0)], 7) : Instance),
    frames [writeRow ⟨0, 1, 3, 3, 4⟩, writeRow ⟨1, 2, 2, 2, 7⟩]) = false := by decide

-- A release date is inclusive, and an earlier start is rejected.
example : verify (bitEncode (([(5, 0)], 7) : Instance), frames [writeRow ⟨5, 6, 6, 6, 7⟩]) =
    true := by decide
example : verify (bitEncode (([(5, 0)], 7) : Instance), frames [writeRow ⟨4, 6, 6, 6, 7⟩]) =
    false := by decide

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletion
