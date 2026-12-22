/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardinessMemNP

/-!
# Checks for unbounded parallel-batching weighted tardiness with release dates
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardiness

open BoundedParallelBatchingReleaseCompletion (IsBatchSequence completion batchLength)

example : unboundedParallelBatchingReleaseWeightedTardinessDec ∈ Cslib.Complexity.NP :=
  unboundedParallelBatchingReleaseWeightedTardiness_mem_NP

/-! ### Batch sequences -/

-- Jobs `0` and `1`, with processing times `2` and `5`, form batch `0`, of length `5`.
example : 2 ≤ batchLength ![2, 5, 1] ![0, 0, 1] 0 ∧
    ∃ k, ![0, 0, 1] k = 0 ∧ ![2, 5, 1] k = batchLength ![2, 5, 1] ![0, 0, 1] 0 :=
  le_batchLength_and_exists_eq ![2, 5, 1] ![0, 0, 1] 0

-- Batch `0` (jobs `0` and `1`) runs on `[0, 5)` and batch `1` (job `2`) on `[5, 6)`.
example : ∃ S : ℕ → ℕ, IsBatchSequence ![2, 5, 1] ![0, 0, 1] S ∧
    ∀ j, S (![0, 0, 1] j) = ![0, 0, 5] j ∧
      completion ![2, 5, 1] ![0, 0, 1] S j = ![0, 0, 5] j + ![5, 5, 1] j :=
  exists_isBatchSequence_of_slots (by decide) (by decide) (by decide) (by decide)

-- Batches `7` and `9`, started at `0` and `10`, give a sequence with batch indices below `2`,
-- starts at most `(0 + 2) + (1 + 1)` and no later completions.
example : ∃ (B' : Fin 2 → ℕ) (S' : ℕ → ℕ), IsBatchSequence ![2, 1] B' S' ∧
    (∀ j, ![0, 1] j ≤ S' (B' j)) ∧ (∀ j, B' j < 2) ∧
    (∀ j, S' (B' j) ≤ ∑ k, (![0, 1] k + ![2, 1] k)) ∧
    ∀ j, completion ![2, 1] B' S' j ≤
      completion ![2, 1] ![7, 9] (fun v => if v = 7 then 0 else 10) j :=
  exists_isBatchSequence_small (by unfold IsBatchSequence batchLength; decide) (by decide)

/-! ### The verifier

Jobs are `(p, r, d, w)` and slots `(batch, start, length, p, cost, total before)`. -/

-- One batch on `[1, 3)`: the costs are `3 (3 - 1) = 6` and `2 (3 - 3) = 0`.
example : verdict ([(2, 0, 1, 3), (1, 1, 3, 2)], 6)
    [(0, 1, 2, 2, 6, 0), (0, 1, 2, 1, 0, 6)] = true := by decide

-- The same schedule costs `6`, above the bound `5`.
example : verdict ([(2, 0, 1, 3), (1, 1, 3, 2)], 5)
    [(0, 1, 2, 2, 6, 0), (0, 1, 2, 1, 0, 6)] = false := by decide

-- Two batches, on `[0, 2)` and `[2, 3)`, cost `3`; batch indices need not be consecutive.
example : verdict ([(2, 0, 1, 3), (1, 1, 3, 2)], 3)
    [(0, 0, 2, 2, 3, 0), (1, 2, 1, 1, 0, 3)] = true := by decide
example : verdict ([(2, 0, 1, 3), (1, 1, 3, 2)], 3)
    [(0, 0, 2, 2, 3, 0), (5, 2, 1, 1, 0, 3)] = true := by decide

-- The second batch may not start before the first ends.
example : verdict ([(2, 0, 1, 3), (1, 1, 3, 2)], 3)
    [(0, 0, 2, 2, 3, 0), (1, 1, 1, 1, 0, 3)] = false := by decide

-- Batches run in the order of their indices.
example : verdict ([(2, 0, 1, 3), (1, 1, 3, 2)], 3)
    [(1, 0, 2, 2, 3, 0), (0, 2, 1, 1, 0, 3)] = false := by decide

-- The second job is released at time `1`, after its batch starts.
example : verdict ([(2, 0, 1, 3), (1, 1, 3, 2)], 10)
    [(0, 0, 2, 2, 3, 0), (0, 0, 2, 1, 0, 3)] = false := by decide

-- Jobs of one batch share its start.
example : verdict ([(2, 0, 1, 3), (1, 1, 3, 2)], 10)
    [(0, 0, 2, 2, 3, 0), (0, 2, 2, 1, 2, 3)] = false := by decide

-- A batch length of `3` is no job's processing time.
example : verdict ([(2, 0, 1, 3), (1, 1, 3, 2)], 20)
    [(0, 1, 3, 2, 9, 0), (0, 1, 3, 1, 2, 9)] = false := by decide

-- A batch length below a processing time is rejected.
example : verdict ([(2, 0, 1, 3)], 10) [(0, 0, 1, 2, 0, 0)] = false := by decide

-- An understated cost, and a running total that skips a cost, are rejected.
example : verdict ([(2, 0, 1, 3), (1, 1, 3, 2)], 3)
    [(0, 0, 2, 2, 2, 0), (1, 2, 1, 1, 0, 2)] = false := by decide
example : verdict ([(2, 0, 1, 3), (1, 1, 3, 2)], 10)
    [(0, 0, 2, 2, 3, 0), (1, 2, 1, 1, 0, 4)] = false := by decide

-- A late job of weight `0` costs nothing.
example : verdict ([(1, 0, 0, 0)], 0) [(0, 0, 1, 1, 0, 0)] = true := by decide

-- A zero processing time is malformed, and every job needs a slot.
example : verdict ([(0, 0, 0, 0)], 5) [(0, 0, 0, 0, 0, 0)] = false := by decide
example : verdict ([(1, 0, 0, 1)], 5) [] = false := by decide

-- With no jobs, the empty certificate meets every bound.
example : verdict ([], 0) [] = true := by decide

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardiness
