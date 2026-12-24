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
and budget `4`. New due dates `3, 3, 6` cost `3 + 6 + 6 = 15 ≤ 4 + 13`, so the check accepts them;
a lowered due date, a changed weight, a missing triple, or new due dates with weighted sum
`19 > 17` are rejected. The instance built for the late-jobs problem has the new triples and
budget `0`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardiness

open BitstringEncoding

example : jobShopFixedJobsWeightedTardinessDec 3 ∈ Cslib.Complexity.NP :=
  jobShopFixedJobsWeightedTardiness_mem_NP 3 le_rfl

private def sample : JobShopFixedJobsWeightedTardinessInstance :=
  ((1, [[(2, 1)], [(1, 1)], [(3, 1)]], 4), [(0, 2, 1), (0, 3, 2), (0, 5, 1)], [])

private def triples (L : List (ℕ × ℕ × ℕ)) : List Bool := bitEncode L

-- Reducing the frame loops traverses the fully delimited sample.
set_option maxRecDepth 8192

example : triplesCheck 3 (bitEncode sample) (triples [(0, 3, 1), (0, 3, 2), (0, 6, 1)]) =
    true := by decide

example : triplesCheck 3 (bitEncode sample) (triples [(0, 1, 1), (0, 3, 2), (0, 5, 1)]) =
    false := by decide

example : triplesCheck 3 (bitEncode sample) (triples [(0, 2, 0), (0, 3, 2), (0, 5, 1)]) =
    false := by decide

example : triplesCheck 3 (bitEncode sample) (triples [(0, 2, 1), (0, 3, 2)]) = false := by
  decide

example : triplesCheck 3 (bitEncode sample) (triples [(0, 8, 1), (0, 3, 2), (0, 5, 1)]) =
    false := by decide

-- The late-jobs instance: the new triples, budget `0`, and the jobs of the sample.
private def lateSample : Option JobShopFixedJobsWeightedTardinessInstance :=
  bitDecode (lateInstance (bitEncode sample) (triples [(0, 3, 1), (0, 3, 2), (0, 6, 1)]))

example : lateSample.map (·.2.1) = some [(0, 3, 1), (0, 3, 2), (0, 6, 1)] := by decide

example : lateSample.map (·.1.2.2) = some 0 := by decide

example : lateSample.map (·.1.2.1) = some [[(2, 1)], [(1, 1)], [(3, 1)]] := by decide

end MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardiness
