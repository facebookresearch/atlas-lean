/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardinessMemNP

/-! # Tests of the no-wait open-shop certificate verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardiness

open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance)
open BitstringEncoding (bitDecode bitEncode delimit)

-- Even the empty schedule requires a witness for zero.
example : verify ([], [], 0) ([0], [], [], []) = true := by decide
example : verify ([], [], 0) ([], [], [], []) = false := by decide

-- Indices may be out of order and repeated.
example : verify ([2], [], 0) ([1, 0, 1], [0], [1], [0]) = true := by decide

-- Jobs use opposite orders. The second job finishes at four, one unit late.
example : verify ([2, 3], [(0, 1)], 1) ([0, 1, 2], [0, 3], [1, 2], [0, 1]) = true := by
  decide

-- The same schedule exceeds a zero budget, even with an accurate allowance column.
example : verify ([2, 3], [(0, 1)], 0) ([0, 1, 2], [0, 3], [1, 2], [0, 1]) = false := by
  decide

-- A large enough budget does not excuse understating the second job's tardiness.
example : verify ([2, 3], [(0, 1)], 1) ([0, 1, 2], [0, 3], [1, 2], [0, 0]) = false := by
  decide

-- Omitting index one cannot hide a waiting gap in the second job.
example : verify ([2, 5], [], 0) ([0, 2], [0, 2], [1, 4], [0, 0]) = false := by decide
example : verify ([2, 5], [], 0) ([0, 1, 2], [0, 2], [1, 4], [0, 0]) = false := by decide

-- The same arc at two different positions must be rejected.
example : verify ([2, 4], [(0, 1), (0, 1)], 0) ([0, 1, 2], [0, 2], [1, 3], [0, 0]) = false := by
  decide

-- Two jobs must not use the same machine at the same time.
example : verify ([2, 2], [], 0) ([0, 1, 2], [0, 0], [1, 1], [0, 0]) = false := by decide

-- Default values at missing positions cannot stand in for a job or an allowance.
example : verify ([4], [(1, 0)], 0) ([0, 1], [2], [3], [0]) = false := by decide
example : verify ([2], [], 0) ([0, 1], [0], [1], []) = false := by decide

-- Decode the framed pair as in the typed verifier's reduction to bit strings.
private def verifyEncoded (x y : List Bool) : Bool :=
  (bitDecode (α := F3UnitChainsLateJobsInstance × Certificate) (delimit x ++ y)).elim false
    (fun p => verify p.1 p.2)

-- A noncanonical binary due date: the payload `[false]` decodes to two.
example : verifyEncoded (delimit (delimit [false]) ++ delimit [])
    (bitEncode (([0, 1], [1], [0], [0]) : Certificate)) = true := by decide

-- Truncated input and truncated certificate.
example : verifyEncoded [true] (bitEncode (([0], [], [], []) : Certificate)) = false := by decide
example : verifyEncoded (bitEncode (([], [], 0) : F3UnitChainsLateJobsInstance)) [true] =
    false := by decide

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardiness
