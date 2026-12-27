/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardinessMemNP

/-! # Tests for the batching certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardiness

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : chainsUnitParallelBatchingTotalTardinessDec ∈ Cslib.Complexity.NP :=
  chainsUnitParallelBatchingTotalTardiness_mem_NP

-- Two jobs share the first batch. The third follows job zero and is one unit late.
private abbrev jobs : Instance := ((([(1, 1, 1), (1, 1, 1), (1, 1, 1)], 1), [(0, 2)]), 2)

private abbrev batches : Cert :=
  (3, [makeRow 0 1 0 1 0, makeRow 1 1 1 1 0, makeRow 2 2 0 1 0])

private theorem accepts : Valid jobs batches := by
  simp [Valid, InputOk, Shape, Direct, RowOk, Compatible, makeRow,
    idx, ticks, finish, lane, total, spent, delay, date, due]

example : chainsUnitParallelBatchingTotalTardinessDec (bitEncode jobs) = true := by
  simpa [chainsUnitParallelBatchingTotalTardinessDec] using sound accepts

-- Sharing a lane in the same batch is forbidden, even without a precedence edge.
example : ¬Compatible [] (makeRow 0 1 0 1 0) (makeRow 1 1 0 1 0) := by
  unfold Compatible
  decide

-- A fabricated later due date cannot erase the third job's delay.
example : ¬RowOk jobs (makeRow 2 2 0 2 0) := by
  unfold RowOk
  decide

-- The next job must carry forward the previous job's charge.
example : ¬Compatible [] (makeRow 0 2 0 1 0) (makeRow 1 1 1 1 0) := by
  unfold Compatible
  decide

-- The precedence list must include transitive pairs and must not fork.
example : ¬Shape [(0, 1), (1, 2)] 3 ∧ ¬Shape [(0, 1), (0, 2)] 3 := by
  simp [Shape, Direct]

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardiness
