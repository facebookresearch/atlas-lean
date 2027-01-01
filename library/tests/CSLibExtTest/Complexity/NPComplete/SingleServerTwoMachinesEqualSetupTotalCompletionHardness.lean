/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletionHardness

/-!
# Tests for the reduction to `P2;S1|s_i=s|ΣC_i`

A list of doubled PARTITION entries of sum `2 b` becomes an instance with two short jobs per entry
and four long jobs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletion

open SingleServerTwoMachinesEqualSetupMakespan (IsSingleServerSchedule)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    singleServerTwoMachinesEqualSetupTotalCompletionDec :=
  satDec_polyManyOneRed_singleServerTwoMachinesEqualSetupTotalCompletion

-- Without entries only the four long jobs remain. Their setups can follow each other without a
-- pause, so the completion times are `2`, `3`, `4` and `5`.
example : target 0 [] = (1, [1, 1, 1, 1], 14) := by decide

example : SingleServerTwoMachinesEqualSetupTotalCompletionFeasible (target 0 []) :=
  (target_iff rfl).2 ⟨[], .slnil, rfl⟩

example : SingleServerTwoMachinesEqualSetupTotalCompletionFeasible (1, [1, 1, 1, 1], 14) :=
  ⟨![0, 1, 0, 1], ![0, 1, 2, 3], by unfold IsSingleServerSchedule; decide, by decide⟩

-- One entry `1`: the short jobs are `12 - 2` and `12 + 2`.
example : target 1 [2] = (73, [158, 10, 158, 14, 158, 158], 2261) := by decide

-- An odd total cannot be split.
example : ¬ SingleServerTwoMachinesEqualSetupTotalCompletionFeasible (target 1 [2]) := by
  rw [target_iff rfl]
  rintro ⟨s, hs, h⟩
  have key : ∀ t ∈ ([2] : List ℕ).sublists, t.sum ≠ 1 := by decide
  exact key s (List.mem_sublists.2 hs) h

-- The entries `1, 0, 1` are split by either `1`; the entry `0` gives two equal short jobs.
example : target 2 [2, 0, 2] =
    (1009, [4144, 16, 36, 52, 4144, 20, 36, 56, 4144, 4144], 73295) := by decide

example : SingleServerTwoMachinesEqualSetupTotalCompletionFeasible (target 2 [2, 0, 2]) :=
  (target_iff rfl).2 ⟨[2], by decide, rfl⟩

-- The total `6` of `1, 1, 4` is even, but no part of the entries sums to `3`.
example : ¬ SingleServerTwoMachinesEqualSetupTotalCompletionFeasible (target 6 [2, 2, 8]) := by
  rw [target_iff rfl]
  rintro ⟨s, hs, h⟩
  have key : ∀ t ∈ ([2, 2, 8] : List ℕ).sublists, t.sum ≠ 6 := by decide
  exact key s (List.mem_sublists.2 hs) h

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletion
