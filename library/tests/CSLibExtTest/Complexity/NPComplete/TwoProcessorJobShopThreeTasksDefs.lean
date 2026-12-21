/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasksDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasks

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open JobShopScheduling (JobShopSchedulingInstance JobShopSchedulingFeasible)

/-- Two processors and two one-task jobs, each a unit task on processor `1`; deadline `D`. -/
private abbrev twoJobs (D : ℕ) : JobShopSchedulingInstance := (2, [[(1, 1)], [(1, 1)]], D)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : JobShopSchedulingInstance) :
    twoProcessorJobShopThreeTasksDec (bitEncode i) = true ↔
      WellFormed i ∧ JobShopSchedulingFeasible i := by
  simp [twoProcessorJobShopThreeTasksDec, bitDecode_bitEncode]

/-- Job `j` starts at time `j`, so both jobs finish by time `2`. -/
private theorem twoJobs_two_feasible : JobShopSchedulingFeasible (twoJobs 2) :=
  ⟨fun t => t.1.1, by decide, by decide, by decide, by decide⟩

/-- Both tasks would have to start at time `0` on processor `1`, which a one-processor schedule
forbids. -/
private theorem twoJobs_one_infeasible : ¬ JobShopSchedulingFeasible (twoJobs 1) := by
  rintro ⟨σ, hinj, -, -, hd⟩
  have a := hd ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have b := hd ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change σ _ + 1 ≤ 1 at a
  change σ _ + 1 ≤ 1 at b
  exact absurd (hinj ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ rfl
    (by omega)) (by decide)

/-- The decision problem accepts the encoding of `twoJobs 2`. -/
example : twoProcessorJobShopThreeTasksDec (bitEncode (twoJobs 2)) = true := by
  have hw : WellFormed (twoJobs 2) := by
    unfold WellFormed JobShopScheduling.WellFormed; decide
  simp [twoProcessorJobShopThreeTasksDec, bitDecode_bitEncode, hw, twoJobs_two_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 1`. -/
example : WellFormed (twoJobs 1) ∧
    twoProcessorJobShopThreeTasksDec (bitEncode (twoJobs 1)) = false := by
  refine ⟨by unfold WellFormed JobShopScheduling.WellFormed; decide, ?_⟩
  simp [twoProcessorJobShopThreeTasksDec, bitDecode_bitEncode, twoJobs_one_infeasible]

/-- A job of four alternating unit tasks has a schedule meeting the deadline `4`, but exceeds
the three-task limit, so the decision problem rejects it only through `WellFormed`. -/
example : JobShopSchedulingFeasible (2, [[(1, 1), (1, 2), (1, 1), (1, 2)]], 4) ∧
    twoProcessorJobShopThreeTasksDec
      (bitEncode ((2, [[(1, 1), (1, 2), (1, 1), (1, 2)]], 4) : JobShopSchedulingInstance)) =
        false := by
  have hw : ¬ WellFormed (2, [[(1, 1), (1, 2), (1, 1), (1, 2)]], 4) := by
    unfold WellFormed JobShopScheduling.WellFormed; decide
  refine ⟨⟨fun t => t.2.1, by decide, by decide, by decide, by decide⟩, ?_⟩
  simp [twoProcessorJobShopThreeTasksDec, bitDecode_bitEncode, hw]

/-- Three tasks per job are allowed: the decision problem accepts one job of three alternating
unit tasks with the deadline `3`. -/
example : twoProcessorJobShopThreeTasksDec
    (bitEncode ((2, [[(1, 1), (1, 2), (1, 1)]], 3) : JobShopSchedulingInstance)) = true := by
  have hw : WellFormed (2, [[(1, 1), (1, 2), (1, 1)]], 3) := by
    unfold WellFormed JobShopScheduling.WellFormed; decide
  have hf : JobShopSchedulingFeasible (2, [[(1, 1), (1, 2), (1, 1)]], 3) :=
    ⟨fun t => t.2.1, by decide, by decide, by decide, by decide⟩
  simp [twoProcessorJobShopThreeTasksDec, bitDecode_bitEncode, hw, hf]

/-- Malformed: three processors, though the parent accepts the instance. -/
example : JobShopScheduling.WellFormed (3, [[(1, 3)]], 1) ∧ ¬ WellFormed (3, [[(1, 3)]], 1) := by
  unfold WellFormed JobShopScheduling.WellFormed; decide

/-- Malformed: a parent clause fails (two consecutive tasks of a job on one processor). -/
example : ¬ WellFormed (2, [[(1, 1), (1, 1)]], 5) := by
  unfold WellFormed JobShopScheduling.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorJobShopThreeTasksDec [true] = false := by
  have h : bitDecode (α := JobShopSchedulingInstance) [true] = none := rfl
  simp [twoProcessorJobShopThreeTasksDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasks
