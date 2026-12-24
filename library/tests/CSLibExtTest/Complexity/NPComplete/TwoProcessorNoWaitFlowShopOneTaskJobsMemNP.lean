/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobsMemNP

/-!
# Tests for the NP certificate of two-processor no-wait flow shop with one-task jobs

Job `0` has tasks of lengths `2` and `1`, and job `1` only a second task, of length `2`; the
deadline is `4`. Job `1` runs on the second processor in `[0, 2)`, and job `0` on the first
processor in `[0, 2)` and on the second in `[2, 3)`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs

private abbrev example₀ : TwoProcessorNoWaitFlowShopOneTaskJobsInstance :=
  ([(true, 2, 1), (false, 0, 2)], 4)

-- The schedule above is accepted.
private theorem accepts_example : Accepts (example₀, ([0, 0], [2, 0], [0, 1])) := by
  simp only [Accepts, Spans, JobOk, PairOk, job]
  decide

-- An accepted certificate gives a well-formed instance with a schedule meeting the deadline.
example : WellFormed example₀ ∧ TwoProcessorNoWaitFlowShopOneTaskJobsFeasible example₀ :=
  sound accepts_example

-- The index list may repeat indices and list them in any order.
example : Accepts (example₀, ([0, 0], [2, 0], [1, 0, 1])) := by
  unfold Accepts Spans JobOk PairOk job
  decide

-- Job `0` would wait between its tasks.
example : ¬ Accepts (example₀, ([0, 0], [3, 0], [0, 1])) := by
  unfold Accepts Spans JobOk PairOk job
  decide

-- Both second tasks would start at time `2`.
example : ¬ Accepts (example₀, ([0, 0], [2, 2], [0, 1])) := by
  unfold Accepts Spans JobOk PairOk job
  decide

-- Without index `1` the list does not cover the jobs.
example : ¬ Accepts (example₀, ([0, 0], [2, 0], [0])) := by
  unfold Accepts Spans JobOk PairOk job
  decide

example : twoProcessorNoWaitFlowShopOneTaskJobsDec ∈ Cslib.Complexity.NP :=
  twoProcessorNoWaitFlowShopOneTaskJobs_mem_NP

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs
