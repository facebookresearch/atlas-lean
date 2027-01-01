/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTimeMemNP

/-!
# Tests for the two-processor open-shop verifier
-/

open MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTime

example : twoProcessorOpenShopMeanFlowTimeDec ∈ Cslib.Complexity.NP :=
  twoProcessorOpenShopMeanFlowTime_mem_NP

-- A job with two empty intervals is legal even at bound zero.
example : checks (2, [[0, 0]], 0) [(1, 0, (0, 0), (0, 0))] = true := by decide

-- On each machine the starts must still be distinct, even with no work to do.
example : checks (2, [[0, 0], [0, 0]], 0)
    [(2, 0, (0, 0), (0, 0)), (1, 0, (0, 0), (0, 0))] = false := by decide

private def crossed : List Row := [(2, 4, (0, 1), (1, 2)), (1, 2, (1, 2), (0, 1))]

-- No task finishes after two, but the sum of completion times is four.
example : checks (2, [[1, 1], [1, 1]], 4) crossed = true := by decide
example : checks (2, [[1, 1], [1, 1]], 3) crossed = false := by decide
example : checks (2, [[1, 1], [1, 1]], 3)
    [(2, 3, (0, 1), (1, 2)), (1, 2, (1, 2), (0, 1))] = false := by decide

-- The empty interval is disjoint even when its start lies inside the other task.
example : checks (2, [[2, 0]], 2) [(1, 2, (0, 2), (1, 1))] = true := by decide

-- An empty table or a forged count must not bypass the all-pairs check.
example : checks (2, [], 0) [] = false := by decide
example : checks (2, [[0, 0], [0, 0]], 0)
    [(1, 0, (0, 0), (0, 0)), (1, 0, (0, 0), (0, 0))] = false := by decide

-- The processor count must be two, and the table must have exactly one row per job.
example : checks (1, [[1, 1], [1, 1]], 4) crossed = false := by decide
example : checks (2, [[1, 1]], 4) crossed = false := by decide

-- Overlapping tasks of one job, malformed job and undecodable instance.
example : checks (2, [[1, 1]], 1) [(1, 1, (0, 1), (0, 1))] = false := by decide
example : checks (2, [[1]], 1) [(1, 1, (0, 1), (1, 1))] = false := by decide
example : twoProcessorOpenShopMeanFlowTimeDec [] = false := rfl

#print axioms twoProcessorOpenShopMeanFlowTime_mem_NP
