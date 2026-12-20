/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsMemNP

/-!
# Three-job MPT flow-shop certificate tests

Stage `0` needs machine `0` and stage `1` needs machines `0` and `1`, so every two operations of
positive length conflict. The jobs have processing times `(1, 1)`, `(1, 0)` and `(0, 1)`, and the
bound is `4`. The tests evaluate the certificate condition `Accepts` that the verifier decides.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs

open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance)
open MetaMathlibExt.BitstringEncoding (bitEncode)

private abbrev example₀ : MultipurposeFlowShopThreeJobsInstance :=
  (2, [[0], [0, 1]], [[1, 1], [1, 0], [0, 1]], 4)

-- The operations run in `[0, 1)`, `[1, 2)`, `[2, 3)` and `[3, 4)`; the zero-length operations
-- occupy no machine time.
private theorem accepts_schedule : Accepts (example₀, ([[0, 1], [2, 3], [0, 3]], 2, [0, 1])) := by
  unfold Accepts Sizes MachineSets Covers Distinct Timetable entry
  decide

-- The certificate yields a well-formed instance and a schedule meeting the bound.
example : WellFormed example₀ ∧ MultiprocessorTaskFlowShopThreeJobsFeasible example₀ :=
  sound accepts_schedule

-- The listed stages may repeat and come in any order.
example : Accepts (example₀, ([[0, 1], [2, 3], [0, 3]], 2, [1, 0, 1])) := by
  unfold Accepts Sizes MachineSets Covers Distinct Timetable entry
  decide

-- The last operation of job two would end at `5 > 4`.
example : ¬ Accepts (example₀, ([[0, 1], [2, 3], [0, 4]], 2, [0, 1])) := by
  unfold Accepts Sizes MachineSets Covers Distinct Timetable entry
  decide

-- Job one would run on machine `0` in `[1, 2)`, together with the second operation of job zero.
example : ¬ Accepts (example₀, ([[0, 1], [1, 3], [0, 3]], 2, [0, 1])) := by
  unfold Accepts Sizes MachineSets Covers Distinct Timetable entry
  decide

-- Without stage `1` the stage list does not cover the stages.
example : ¬ Accepts (example₀, ([[0, 1], [2, 3], [0, 3]], 2, [0])) := by
  unfold Accepts Sizes MachineSets Covers Distinct Timetable entry
  decide

-- An input that decodes to no instance is rejected before the certificate is read.
example : verify testAccepts.run ([true], []) = false := by
  decide

example : multiprocessorTaskFlowShopThreeJobsDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskFlowShopThreeJobs_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs
