/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletionMemNP

/-! # A full first batch, a zero weight and a chain crossing two slots -/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion

example : chainsUnitParallelBatchingWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  chainsUnitParallelBatchingWeightedCompletion_mem_NP

private def jobs : Inst := (2, [(1, 2), (1, 0), (1, 3)], 8, [(0, 2)])

private def plan (pos : ℕ) (copies : List ℕ) : Cert :=
  (3, [0, 1, 2], [(0, 0, [2]), (0, pos, [0]), (1, 0, copies)], [2, 0, 6])

-- The first two jobs can share a slot but not a position in it.
example : Valid jobs (plan 1 [3, 3]) := by
  simp [Valid, jobs, plan, row, Covers, Chains, Direct, List.getD]

example : ¬ Valid jobs (plan 0 [3, 3]) := by
  simp [Valid, jobs, plan, row, Covers, Chains, Direct, List.getD]

-- Correct claimed total, but the last job has one weight copy too few.
example : ¬ Valid jobs (plan 1 [3]) := by
  simp [Valid, jobs, plan, row, Covers, Chains, Direct, List.getD]

example : ¬ Covers 3 [0, 2, 2] := by simp [Covers]

-- A fork is not a union of chains.
example : ¬ Chains [0, 1, 2] [(0, 1), (0, 2)] := by simp [Chains, Direct]

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion
