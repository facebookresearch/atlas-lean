/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopMemNP

/-! # Two-processor no-wait open-shop certificate tests -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShop

open BitstringEncoding OpenShopScheduling

example : twoProcessorNoWaitOpenShopDec ∈ Cslib.Complexity.NP :=
  twoProcessorNoWaitOpenShop_mem_NP

-- No jobs need no rows, but there must be two processors and a positive deadline.
example : verify (bitEncode ((2, [], 1) : OpenShopSchedulingInstance), []) = true := by decide
example : verify (bitEncode ((2, [], 0) : OpenShopSchedulingInstance), []) = false := by decide
example : verify (bitEncode ((3, [], 1) : OpenShopSchedulingInstance), []) = false := by decide
example : verify ([true], []) = false := by decide

-- One job: its task on processor `1` runs on `[0, 1)`, then its task on processor `0` on `[1, 3)`.
private def single : List Bool := bitEncode ((2, [[2, 1]], 3) : OpenShopSchedulingInstance)

example : verify (single, bitEncode ([(0, (1, 3), (0, 1))] : List Slots)) = true := by decide

-- The other order also fits: processor `0` on `[0, 2)`, then processor `1` on `[2, 3)`.
example : verify (single, bitEncode ([(0, (0, 2), (2, 3))] : List Slots)) = true := by decide

-- A gap between the two tasks of the job is rejected, even when the deadline is met.
example : verify (bitEncode ((2, [[2, 1]], 4) : OpenShopSchedulingInstance),
    bitEncode ([(0, (2, 4), (0, 1))] : List Slots)) = false := by decide

-- A task ending after the deadline is rejected.
example : verify (bitEncode ((2, [[2, 1]], 2) : OpenShopSchedulingInstance),
    bitEncode ([(0, (0, 2), (2, 3))] : List Slots)) = false := by decide

-- A row whose end is not its start plus the task length is rejected.
example : verify (single, bitEncode ([(0, (1, 2), (0, 1))] : List Slots)) = false := by decide

-- Two jobs with zero lengths: they must start at different times on each processor.
private def twins : List Bool := bitEncode ((2, [[0, 0], [0, 0]], 1) : OpenShopSchedulingInstance)

-- A row with tag `t` whose two tasks both start and end at time `s`.
private def still (t s : ℕ) : Slots := (t, (s, s), (s, s))

example : verify (twins, bitEncode [still 0 0, still 1 1]) = true := by decide
example : verify (twins, bitEncode [still 0 0, still 1 0]) = false := by decide

-- Equal or decreasing tags cannot evade the comparison of the two rows.
example : verify (twins, bitEncode [still 0 0, still 0 0]) = false := by decide
example : verify (twins, bitEncode [still 1 0, still 0 1]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShop
