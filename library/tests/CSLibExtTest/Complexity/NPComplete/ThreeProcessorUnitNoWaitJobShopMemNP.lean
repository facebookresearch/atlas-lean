/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopMemNP

/-! # Tests for the three-processor unit-time no-wait job-shop verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShop

open JobShopScheduling (JobShopSchedulingInstance)
open BitstringEncoding (bitEncode)

example : threeProcessorUnitNoWaitJobShopDec ∈ Cslib.Complexity.NP :=
  threeProcessorUnitNoWaitJobShop_mem_NP

private def input : List Bool :=
  bitEncode ((3, [[(1, 1), (1, 2)], [(1, 2)]], 3) : JobShopSchedulingInstance)

-- Unequal row lengths, simultaneous tasks on different processors, last finish at the deadline.
example : verify (input, bitEncode ([[(1, 1), (2, 2)], [(1, 2)]] : List Row)) = true := by
  decide +kernel

-- The later task of the first job collides with the second job.
example : verify (input, bitEncode ([[(1, 1), (2, 2)], [(2, 2)]] : List Row)) = false := by
  decide +kernel

-- Idle time within the first job is not permitted, even though every task finishes in time.
example : verify (input, bitEncode ([[(0, 1), (2, 2)], [(1, 2)]] : List Row)) = false := by
  decide +kernel

-- A certificate cannot substitute a different processor or omit a job.
example : verify (input, bitEncode ([[(1, 1), (2, 3)], [(1, 2)]] : List Row)) = false := by
  decide +kernel

example : verify (input, bitEncode ([[(1, 1), (2, 2)]] : List Row)) = false := by
  decide +kernel

-- The last start must be strictly below the deadline, and every row must be complete.
example : verify (input, bitEncode ([[(2, 1), (3, 2)], [(1, 2)]] : List Row)) = false := by
  decide +kernel

example : verify (input, bitEncode ([[(1, 1)], [(1, 2)]] : List Row)) = false := by
  decide +kernel

-- A noncanonical encoding of 2 still has successor 3. Incrementing the raw word
-- without normalization would instead give 1.
example : follows (BitstringEncoding.delimit [false] ++ bitEncode (1 : ℕ))
    (bitEncode ((3, 2) : ℕ × ℕ)) = true := by decide

-- No jobs is allowed; an empty job and truncated frames are not.
example : verify (bitEncode ((3, [], 1) : JobShopSchedulingInstance), []) = true := by decide

example : verify (bitEncode ((3, [[]], 1) : JobShopSchedulingInstance),
    bitEncode ([[]] : List Row)) = false := by decide

example : verify ([true], []) = false := by decide

example : verify (input, [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShop
