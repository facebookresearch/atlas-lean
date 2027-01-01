/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardinessMemNP

/-!
# Tests of the job-shop total-weighted-tardiness certificate check

The sample has three single-operation jobs on one machine, due dates `2, 3, 5`, weights `1, 2, 1`
and budget `4`. Keeping release dates and weights, extending the due dates to `3, 3, 6` costs
`1 + 0 + 1 = 2 ≤ 4`. The triple check rejects a lowered due date, a changed weight, a missing
triple, or an extension costing `6 > 4`. The modified instance has the new triples and budget `0`.
With the accepted extension the verifier accepts starts `0, 2, 3` and completions `2, 3, 6`, but
rejects starts `0, 1, 3` and completions `2, 2, 6` because the first two jobs overlap.
-/

namespace MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardiness

example : jobShopFixedJobsWeightedTardinessDec 3 ∈ Cslib.Complexity.NP :=
  jobShopFixedJobsWeightedTardiness_mem_NP 3 le_rfl

private def sample : JobShopFixedJobsWeightedTardinessInstance :=
  ((1, [[(2, 1)], [(1, 1)], [(3, 1)]], 4), [(0, 2, 1), (0, 3, 2), (0, 5, 1)], [])

private def proposed : List (ℕ × ℕ × ℕ) := [(0, 3, 1), (0, 3, 2), (0, 6, 1)]

example : triplesCheck 3 sample proposed = true := by decide

example : triplesCheck 3 sample [(0, 1, 1), (0, 3, 2), (0, 5, 1)] = false := by decide

example : triplesCheck 3 sample [(0, 2, 0), (0, 3, 2), (0, 5, 1)] = false := by decide

example : triplesCheck 3 sample [(0, 2, 1), (0, 3, 2)] = false := by decide

example : triplesCheck 3 sample [(0, 8, 1), (0, 3, 2), (0, 5, 1)] = false := by decide

-- The late-jobs instance: the new triples, budget `0`, and the jobs of the sample.
private def lateSample := late sample proposed

example : lateSample.2.1 = [(0, 3, 1), (0, 3, 2), (0, 6, 1)] := by decide

example : lateSample.1.2.2 = 0 := by decide

example : lateSample.1.2.1 = [[(2, 1)], [(1, 1)], [(3, 1)]] := by decide

-- The second job can start at time 2, but starting it at time 1 overlaps the first.
example : check 3 (sample, proposed, [(2, [0]), (3, [2]), (6, [3])]) = true := by decide

example : check 3 (sample, proposed, [(2, [0]), (2, [1]), (6, [3])]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardiness
