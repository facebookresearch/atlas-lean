/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespanHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# The instance map and NP-hardness of BOUNDED PARALLEL-BATCHING MAKESPAN WITH RELEASE DATES
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete BoundedParallelBatchingReleaseMakespan
open MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion
open Cslib.Complexity

example : PolyManyOneRed Cslib.CookLevin.satDec boundedParallelBatchingReleaseMakespanDec :=
  satDec_polyManyOneRed_boundedParallelBatchingReleaseMakespan

example : NPHard boundedParallelBatchingReleaseMakespanDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_boundedParallelBatchingReleaseMakespan

-- Due dates `3`, `5` and `5` with lateness bound `1`: the largest due date is `5`, so the
-- release dates are `2`, `0` and `0` and the makespan bound is `6`.
example : toRelease (2, [(1, 3), (2, 5), (4, 5)], 1) = (2, [(1, 2), (2, 0), (4, 0)], 6) := by
  decide

-- Equal due dates give release dates `0`; the largest due date moves into the bound.
example : toRelease (1, [(3, 7), (2, 7)], 0) = (1, [(3, 0), (2, 0)], 7) := by decide

-- Without jobs the largest due date is `0`.
example : toRelease (1, [], 4) = (1, [], 4) := by decide

-- A source instance with capacity `0` stays malformed: the capacity is kept.
example : (toRelease (0, [(1, 2), (1, 2)], 0)).1 = 0 := rfl

example : boundedParallelBatchingReleaseMakespanDec
    (bitEncode ((0, [], 0) : BoundedParallelBatchingReleaseCompletionInstance)) = false := by
  simp [boundedParallelBatchingReleaseMakespanDec, bitDecode_bitEncode, WellFormed]
