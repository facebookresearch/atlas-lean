/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTimeMemNP

/-! # Three-processor job-shop mean flow time certificate tests -/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime

open BitstringEncoding JobShopScheduling

example : threeProcessorJobShopThreeJobsMeanFlowTimeDec ∈ Cslib.Complexity.NP :=
  threeProcessorJobShopThreeJobsMeanFlowTime_mem_NP

-- Three jobs of one task of length `1` on processors `1`, `2` and `3` run together, each
-- completing at time `1`.
private def spread (K : ℕ) : JobShopSchedulingInstance :=
  (3, [[(1, 1)], [(1, 2)], [(1, 3)]], K)

private def spreadCert : Cert := ((1, [(0, 1, 1)]), (1, [(0, 1, 2)]), (1, [(0, 1, 3)]))

example : check (spread 3, spreadCert) = true := by decide +kernel

-- The completion times sum to more than the bound `2`.
example : check (spread 2, spreadCert) = false := by decide +kernel

-- Malformed bit strings fail to decode before the check runs.
example : bitDecode (α := JobShopSchedulingInstance) [true] = none := by decide +kernel
example : bitDecode (α := Cert) [true] = none := by decide +kernel
example : bitDecode (α := Cert) (bitEncode spreadCert).dropLast = none := by decide +kernel

-- The instance needs three processors and three jobs.
example : check ((2, [[(1, 1)], [(1, 2)], [(1, 3)]], 3), spreadCert) = false := by decide +kernel
example : check ((3, [[(1, 1)], [(1, 2)]], 3), spreadCert) = false := by decide +kernel

-- The first line omits a task, even though its single slot matches the first task.
example : check ((3, [[(1, 1), (1, 2)], [(1, 2)], [(1, 3)]], 4), spreadCert) = false := by
  decide +kernel

-- Two jobs on processor `1` must not overlap: the second one waits for the first.
private def shared : JobShopSchedulingInstance :=
  (3, [[(1, 1)], [(1, 1)], [(1, 2)]], 4)

example : check (shared,
    ((1, [(0, 1, 1)]), (2, [(1, 1, 1)]), (1, [(0, 1, 2)]))) = true := by decide +kernel
example : check (shared,
    ((1, [(0, 1, 1)]), (1, [(0, 1, 1)]), (1, [(0, 1, 2)]))) = false := by decide +kernel

-- Within a job, tasks of length `0` on processors `1`, `2`, `1` may not all start at time `0`:
-- its first and third tasks would share processor `1` and a start time.
private def zeros : JobShopSchedulingInstance :=
  (3, [[(0, 1), (0, 2), (0, 1)], [(1, 3)], [(1, 3)]], 4)

example : check (zeros,
    ((1, [(0, 0, 1), (0, 0, 2), (1, 0, 1)]), (1, [(0, 1, 3)]), (2, [(1, 1, 3)]))) = true := by
  decide +kernel
example : check (zeros,
    ((0, [(0, 0, 1), (0, 0, 2), (0, 0, 1)]), (1, [(0, 1, 3)]), (2, [(1, 1, 3)]))) = false := by
  decide +kernel

-- A repeated processor three positions later also rules out simultaneous starts.
example : check ((3, [[(0, 1), (0, 2), (0, 3), (0, 1)], [(1, 2)], [(1, 3)]], 4),
    ((0, [(0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 1)]), (2, [(1, 1, 2)]), (2, [(1, 1, 3)]))) =
      false := by
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime
