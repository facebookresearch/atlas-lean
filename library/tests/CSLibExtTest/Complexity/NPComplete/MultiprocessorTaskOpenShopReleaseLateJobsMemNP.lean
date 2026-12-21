/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobsMemNP

/-! # Checks for the unit-time MPT open-shop certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobs

example : multiprocessorTaskOpenShopReleaseLateJobsDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskOpenShopReleaseLateJobs_mem_NP

-- Both jobs are released at 2 and due at 3; their only operations need the same machine.
private abbrev simultaneous : Shop := (1, [[0]], [([1], 2, 3), ([1], 2, 3)], 1)

-- A job with a ticket need not provide usable slots. The other job finishes on time.
example : accepts simultaneous (3, [2, 1], [0, 1], [[], [2]]) := by
  simp [accepts, listed, falls, shape, budget, timely, compatible, over, keys, reserved,
    ticket, slot, List.getD]

-- The same ticket cannot justify postponing both jobs.
example : ¬ budget simultaneous (3, [2, 1], [0, 0], []) := by
  simp [budget, over, keys, reserved, ticket, List.getD]

-- Without postponement, simultaneous operations conflict.
example : ¬ compatible simultaneous (3, [2, 1], [1, 1], [[2], [2]]) := by
  simp [compatible, over, keys, reserved, ticket, slot, List.getD]

-- Repeating an index cannot hide the second job.
example : ¬ listed simultaneous (3, [2, 2], [1, 1], []) := by
  simp [listed, keys, falls]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobs
