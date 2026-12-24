/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTimeMemNP

/-! # Two-processor job-shop mean flow time certificate tests -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime

open BitstringEncoding JobShopScheduling

example : twoProcessorJobShopMeanFlowTimeDec ∈ Cslib.Complexity.NP :=
  twoProcessorJobShopMeanFlowTime_mem_NP

-- No jobs need no rows, but there must be two processors and a positive bound.
example : verify (bitEncode ((2, [], 1) : JobShopSchedulingInstance), []) = true := by decide
example : verify (bitEncode ((2, [], 0) : JobShopSchedulingInstance), []) = false := by decide
example : verify (bitEncode ((3, [], 1) : JobShopSchedulingInstance), []) = false := by decide
example : verify ([true], []) = false := by decide

-- One job: a task of length `2` on processor `1`, then a task of length `1` on processor `2`. It
-- completes at time `3`.
private def single (K : ℕ) : List Bool :=
  bitEncode ((2, [[(2, 1), (1, 2)]], K) : JobShopSchedulingInstance)

private def singleRows : List Row := [(0, (0, 3), [(0, (0, 2), 1), (1, (2, 3), 2)])]

example : verify (single 3, bitEncode singleRows) = true := by decide +kernel

-- A completion time above the bound is rejected.
example : verify (single 2, bitEncode singleRows) = false := by decide +kernel

-- The second task may not start before the first one ends.
example : verify (single 4, bitEncode
    ([(0, (0, 2), [(0, (0, 2), 1), (1, (1, 2), 2)])] : List Row)) = false := by
  decide +kernel

-- Consecutive tasks of a job on the same processor make the instance malformed.
example : verify (bitEncode ((2, [[(1, 1), (1, 1)]], 4) : JobShopSchedulingInstance),
    bitEncode ([(0, (0, 2), [(0, (0, 1), 1), (1, (1, 2), 1)])] : List Row)) = false := by
  decide +kernel

-- Two jobs of one task of length `1` on processor `1`: they run one after the other, completing at
-- times `1` and `2`.
private def pair : List Bool := bitEncode ((2, [[(1, 1)], [(1, 1)]], 3) : JobShopSchedulingInstance)

example : verify (pair, bitEncode
    ([(0, (0, 1), [(0, (0, 1), 1)]), (1, (1, 3), [(0, (1, 2), 1)])] : List Row)) = true := by
  decide +kernel

-- Overlapping tasks on one processor are rejected, and equal row tags cannot hide the overlap.
example : verify (pair, bitEncode
    ([(0, (0, 1), [(0, (0, 1), 1)]), (1, (1, 2), [(0, (0, 1), 1)])] : List Row)) = false := by
  decide +kernel
example : verify (pair, bitEncode
    ([(0, (0, 1), [(0, (0, 1), 1)]), (0, (1, 2), [(0, (0, 1), 1)])] : List Row)) = false := by
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime
