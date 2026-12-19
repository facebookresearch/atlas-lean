/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletion

open RobotFlowShopThreeMachinesWeightedTardiness
  (RobotFlowShopThreeMachinesWeightedTardinessInstance Job IsRobotSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : RobotFlowShopThreeMachinesWeightedTardinessInstance) :
    robotFlowShopThreeMachinesUnitReleaseCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ RobotFlowShopThreeMachinesUnitReleaseCompletionFeasible i := by
  simp [robotFlowShopThreeMachinesUnitReleaseCompletionDec, bitDecode_bitEncode]

/-- One job with unit transports, release date `2` and weight `w`, with bound `K`. -/
private abbrev oneJob (w K : ℕ) : RobotFlowShopThreeMachinesWeightedTardinessInstance :=
  ([(1, 1, 2, w)], K)

/-- Starting at the release date `2`, the job completes at `7`. -/
private theorem oneJob_seven_feasible :
    RobotFlowShopThreeMachinesUnitReleaseCompletionFeasible (oneJob 1 7) :=
  ⟨fun _ => 2, fun _ => 3, fun _ => 4, fun _ => 5, fun _ => 6,
    by unfold IsRobotSchedule; decide, by decide, by decide⟩

/-- The job cannot start before `2`, so it completes at `7` or later. -/
private theorem oneJob_six_infeasible :
    ¬ RobotFlowShopThreeMachinesUnitReleaseCompletionFeasible (oneJob 1 6) := by
  rintro ⟨a, b, c, e, f, ⟨h, -⟩, hr, hs⟩
  have h0 : a 0 + 1 ≤ b 0 ∧ b 0 + 1 ≤ c 0 ∧ c 0 + 1 ≤ e 0 ∧ e 0 + 1 ≤ f 0 := h 0
  have hr0 : 2 ≤ a 0 := hr 0
  have hj := (Finset.single_le_sum
    (f := fun j => ((oneJob 1 6).1.get j).2.2.2 * (f j + 1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)).trans hs
  change 1 * (f 0 + 1) ≤ 6 at hj
  omega

/-- The decision problem accepts the encoding of `oneJob 1 7`. -/
example : robotFlowShopThreeMachinesUnitReleaseCompletionDec (bitEncode (oneJob 1 7)) = true := by
  have hw : WellFormed (oneJob 1 7) := by unfold WellFormed; decide
  simp [robotFlowShopThreeMachinesUnitReleaseCompletionDec, bitDecode_bitEncode, hw,
    oneJob_seven_feasible]

/-- It rejects the encoding of the well-formed instance `oneJob 1 6`. -/
example : WellFormed (oneJob 1 6) ∧
    robotFlowShopThreeMachinesUnitReleaseCompletionDec (bitEncode (oneJob 1 6)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [robotFlowShopThreeMachinesUnitReleaseCompletionDec, bitDecode_bitEncode,
    oneJob_six_infeasible]

/-- Malformed: weight `2`. The feasibility predicate alone accepts it with bound `14`. -/
example : RobotFlowShopThreeMachinesUnitReleaseCompletionFeasible (oneJob 2 14) ∧
    ¬ WellFormed (oneJob 2 14) ∧
    robotFlowShopThreeMachinesUnitReleaseCompletionDec (bitEncode (oneJob 2 14)) = false := by
  have hw : ¬ WellFormed (oneJob 2 14) := by unfold WellFormed; decide
  refine ⟨⟨fun _ => 2, fun _ => 3, fun _ => 4, fun _ => 5, fun _ => 6,
    by unfold IsRobotSchedule; decide, by decide, by decide⟩, hw, ?_⟩
  simp [robotFlowShopThreeMachinesUnitReleaseCompletionDec, bitDecode_bitEncode, hw]

/-- The release date is the third entry of a job. -/
example : releaseDate (oneJob 1 7) 0 = 2 := rfl

/-- A lone continuation bit is a truncated instance encoding. -/
example : robotFlowShopThreeMachinesUnitReleaseCompletionDec [true] = false := by
  have h : bitDecode (α := RobotFlowShopThreeMachinesWeightedTardinessInstance) [true] = none := rfl
  simp [robotFlowShopThreeMachinesUnitReleaseCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletion
