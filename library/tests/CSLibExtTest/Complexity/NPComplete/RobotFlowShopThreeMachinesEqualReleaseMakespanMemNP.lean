/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespanMemNP

/-!
# Tests of the robot flow shop verifier

The two transports of each job share one robot with both transports of every other job.
-/

namespace CSLibExtTest.RobotFlowShopThreeMachinesEqualReleaseMakespan

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespan

example : robotFlowShopThreeMachinesEqualReleaseMakespanDec ∈ Cslib.Complexity.NP :=
  robotFlowShopThreeMachinesEqualReleaseMakespan_mem_NP

private def twins : RobotFlowShopThreeMachinesEqualReleaseMakespanInstance :=
  ([(2, 2, 0), (2, 2, 0)], 1, 12)

private def first : Visits := ⟨0, (0, 1), (1, 3), (3, 4), (4, 6), (6, 7)⟩
private def second : Visits := ⟨1, (1, 2), (6, 8), (8, 9), (9, 11), (11, 12)⟩

private def witness (r : Visits) : List Bool := frames [encodeVisits first, encodeVisits r]

-- Equal job data, touching robot intervals and a final completion exactly at the deadline.
example : verify (bitEncode twins, witness second) = true := by decide +kernel

-- The second job's first transport overlaps the first job's second transport only.
example : verify (bitEncode twins,
    witness ⟨1, (1, 2), (3, 5), (5, 6), (7, 9), (9, 10)⟩) = false := by decide +kernel

-- Repeating a label must not exempt two identical rows from conflict checking.
example : verify (bitEncode twins, witness first) = false := by decide +kernel

-- A missing job, an incorrect endpoint, and an undecodable input.
example : verify (bitEncode twins, frames [encodeVisits first]) = false := by decide +kernel
example : verify (bitEncode twins, witness { second with f := (11, 11) }) = false := by
  decide +kernel
example : verify ([], witness second) = false := by decide +kernel

-- A zero-time move inside another transport is allowed; the release date still applies.
private def emptyMove (release : ℕ) : RobotFlowShopThreeMachinesEqualReleaseMakespanInstance :=
  ([(2, 2, 0), (0, 0, release)], 1, 7)

private def withEmpty : List Bool := witness ⟨1, (1, 2), (2, 2), (2, 3), (3, 3), (3, 4)⟩

example : verify (bitEncode (emptyMove 1), withEmpty) = true := by decide +kernel
example : verify (bitEncode (emptyMove 2), withEmpty) = false := by decide +kernel

end CSLibExtTest.RobotFlowShopThreeMachinesEqualReleaseMakespan
