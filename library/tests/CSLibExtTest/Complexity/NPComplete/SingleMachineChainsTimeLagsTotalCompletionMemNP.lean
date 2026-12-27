/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletionMemNP

/-!
# Tests for the single-machine chain certificate
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion

example : singleMachineChainsTimeLagsTotalCompletionDec ∈ Cslib.Complexity.NP :=
  singleMachineChainsTimeLagsTotalCompletion_mem_NP

-- The second chain runs during the lag. The certificate accumulates completions
-- in chain order (1, 3, 2), not chronological order.
private def interleaved : Table :=
  [[(0, 1, 2, 0), (2, 3, 0, 1), (0, 0, 0, 4)],
   [(1, 2, 0, 4), (0, 0, 0, 6)], [(0, 0, 0, 6)]]

example : Accept ([[1, 1], [1]], 1, 6) (indices 3) interleaved := by
  unfold Accept Valid
  decide

example : ¬ Accept ([[1, 1], [1]], 2, 6) (indices 3) interleaved := by
  unfold Accept Valid
  decide

example : ¬ Accept ([[1, 1], [1]], 1, 5) (indices 3) interleaved := by
  unfold Accept Valid
  decide

-- All sums check out, but the two jobs overlap.
example : ¬ Accept ([[1], [1]], 0, 2) (indices 3)
    [[(0, 1, 0, 0), (0, 0, 0, 1)], [(0, 1, 0, 1), (0, 0, 0, 2)], [(0, 0, 0, 2)]] := by
  unfold Accept Valid
  decide

-- Omitting an index must not let the certificate skip a job.
example : ¬ Valid [(0, 1), (2, 3)] := by unfold Valid; decide

-- Zero-duration jobs can coincide. No positive start or completion is required.
example : Accept ([[0, 0]], 0, 0) (indices 3) [] := by
  unfold Accept Valid
  decide

example : ¬ Accept ([[]], 0, 0) (indices 2) [] := by
  unfold Accept Valid
  decide

end MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion
