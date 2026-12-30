/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedLateJobsHardness

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedLateJobs

open BitstringEncoding

-- Repeated entries have distinct release windows.
example : make 2 [2, 2] = ([(3, 0, 5, 3), (3, 3, 8, 3), (5, 0, 5, 2), (5, 3, 8, 2)], 2) := rfl

example : unboundedParallelBatchingReleaseWeightedLateJobsDec (bitEncode (make 2 [2, 2])) = true :=
  (answer 2 [2, 2] rfl).mpr ⟨[2], (List.Sublist.refl [2]).cons 2, rfl⟩

-- Zero slack and a weight-zero item still give positive processing times.
example : unboundedParallelBatchingReleaseWeightedLateJobsDec (bitEncode (make 0 [0])) = true :=
  (answer 0 [0] rfl).mpr ⟨[], List.nil_sublist _, rfl⟩

-- Doubling a singleton of odd weight gives an item too large for the slack.
example : unboundedParallelBatchingReleaseWeightedLateJobsDec (bitEncode (make 1 [2])) = false := by
  rw [Bool.eq_false_iff, ne_eq, answer 1 [2] rfl]
  rintro ⟨ys, hy, hsum⟩
  rcases List.sublist_singleton.mp hy with rfl | rfl <;> simp at hsum

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedLateJobs
