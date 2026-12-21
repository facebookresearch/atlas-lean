/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespanMemNP

/-! # Tests for the in-tree flow shop certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespan

example : multipurposeFlowShopInTreeReleaseMakespanDec ∈ Cslib.Complexity.NP :=
  multipurposeFlowShopInTreeReleaseMakespan_mem_NP

-- Zero jobs still require a valid stage list but no table entries.
private theorem emptySchedule : Accept (1, [[0]], [], [], 0) (indices 0, indices 1, []) := by
  simp [Accept, valid_iff, StageCheck, TreeCheck, Immediate, Runs, Placed, Compatible, indices,
    List.range_succ, cell, List.getD]

-- Two stages, two jobs, and the second job released as the first one completes.
example : Accept (2, [[0], [1]], [0, 2], [(0, 1)], 4)
    (indices 2, indices 2, [[(0, 0), (1, 1)], [(2, 0), (3, 1)]]) := by
  simp [Accept, valid_iff, StageCheck, TreeCheck, Immediate, Runs, Placed, Compatible, indices,
    List.range_succ, cell, List.getD]

-- A duplicated index cannot hide a missing job, even with the right count.
example : ¬ Valid [0, 0] (2, [0, 0]) := by
  rw [valid_iff]
  decide

-- Distinct stage lists can denote the same set of machines.
example : ¬ StageCheck 2 [[0, 1], [1, 0, 1]] [0, 1] := by
  unfold StageCheck
  decide

-- A transitive edge does not add a second immediate successor.
example : TreeCheck [(0, 1), (1, 2), (0, 2)] (indices 3) ∧
    ¬ TreeCheck [(0, 1), (0, 2)] (indices 3) := by
  simp [TreeCheck, Immediate, indices, List.range_succ]

-- Missing cells default to the same machine and time, so these jobs collide.
example : ¬ Runs (1, [[0]], [0, 0], [], 1) [0, 1] [0] [] := by
  unfold Runs Placed Compatible
  decide

-- The start time is allowed at release but not at the deadline.
example : Placed (1, [[0]], [4], [], 5) 0 0 (4, 0) ∧
    ¬ Placed (1, [[0]], [4], [], 5) 0 0 (5, 0) := by
  unfold Placed
  decide

-- A valid empty schedule passes, but truncating the certificate causes rejection.
example : ∃ v : Bits × Bits → Bool, ComplexityTheory.IsPolyTime v ∧
    v (BitstringEncoding.bitEncode ((1, [[0]], [], [], 0) : Input),
      BitstringEncoding.bitEncode ((indices 0, indices 1, []) : Cert)) = true ∧
    ∀ x, v (x, [true]) = false := by
  obtain ⟨v, hv, spec⟩ := verifier
  refine ⟨v, hv, ?_, fun x => ?_⟩
  · rw [spec]
    exact ⟨_, _, BitstringEncoding.bitDecode_bitEncode _, BitstringEncoding.bitDecode_bitEncode _,
      emptySchedule⟩
  · have h : BitstringEncoding.bitDecode (α := Cert) [true] = none := rfl
    rw [← Bool.not_eq_true, spec]
    simp [h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespan
