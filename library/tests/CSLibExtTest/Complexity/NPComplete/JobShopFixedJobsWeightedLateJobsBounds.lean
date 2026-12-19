/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobsBounds

/-!
# Tests of job-shop time certificates
-/

namespace MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs

open JobShopFixedJobsWeightedTardiness

-- A zero-length operation ends at its start. The next operation on that machine
-- belongs to a different job and starts strictly later.
private abbrev shop : JobShopFixedJobsWeightedTardinessInstance :=
  ((2, [[(0, 1), (2, 2)], [(1, 1)], [(3, 2)]], 0), [(0, 2, 1), (0, 2, 1), (0, 5, 1)], [])

example : operationTimes shop (fun t => t.1.val) = [[(0, 0), (0, 2)], [(1, 2)], [(2, 5)]] := by
  decide

-- A job without any operations has an empty row, not a fabricated end time.
example : operationTimes ((1, [[]], 0), [(0, 0, 0)], []) (fun _ => 5) = [[]] := by
  decide

end MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs
