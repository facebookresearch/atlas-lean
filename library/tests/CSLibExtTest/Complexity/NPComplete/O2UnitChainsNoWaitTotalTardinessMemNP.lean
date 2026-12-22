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
open BitstringEncoding (bitEncode)

private def accepts (x : F3UnitChainsLateJobsInstance) (y : Certificate) : Bool :=
  verify (bitEncode x, bitEncode y)

-- Empty schedule; the index list still has to start with a witness for zero.
example : accepts ([], [], 0) ([0], [], [], []) = true := by decide

-- Jobs use opposite orders. The second job finishes at four, one unit late.
example : accepts ([2, 3], [(0, 1)], 1) ([0, 1, 2], [0, 3], [1, 2], [0, 1]) = true := by
  decide

-- The same schedule exceeds a zero budget, even with an accurate allowance column.
example : accepts ([2, 3], [(0, 1)], 0) ([0, 1, 2], [0, 3], [1, 2], [0, 1]) = false := by
  decide

-- Omitting index one cannot hide a waiting gap in the second job.
example : accepts ([2, 5], [], 0) ([0, 2], [0, 2], [1, 4], [0, 0]) = false := by decide

-- The same arc at two different positions must be rejected.
example : accepts ([2, 4], [(0, 1), (0, 1)], 0) ([0, 1, 2], [0, 2], [1, 3], [0, 0]) = false := by
  decide

-- A noncanonical binary due date: the payload `[false]` decodes to two.
example : verify (BitstringEncoding.delimit (BitstringEncoding.delimit [false]) ++
    BitstringEncoding.delimit [], bitEncode (([0, 1], [1], [0], [0]) : Certificate)) = true := by
  decide

-- Two jobs must not use the same machine at the same time.
example : accepts ([2, 2], [], 0) ([0, 1, 2], [0, 0], [1, 1], [0, 0]) = false := by decide

-- Truncated input and truncated certificate.
example : verify ([true], bitEncode (([0], [], [], []) : Certificate)) = false := by decide
example : verify (bitEncode (([], [], 0) : F3UnitChainsLateJobsInstance), [true]) = false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardiness
