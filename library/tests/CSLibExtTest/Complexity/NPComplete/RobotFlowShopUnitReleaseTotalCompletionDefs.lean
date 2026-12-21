/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletionDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletion

open RobotFlowShopUnitWeightedTardiness (IsUnitRobotFlowShopSchedule)
open UnitFlowShopTransportationDelaysReleaseTimes
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : UnitFlowShopTransportationDelaysReleaseTimesInstance) :
    robotFlowShopUnitReleaseTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ RobotFlowShopUnitReleaseTotalCompletionFeasible i := by
  simp [robotFlowShopUnitReleaseTotalCompletionDec, bitDecode_bitEncode]

/-- Job `0` runs on `M₁` at `0`, is carried during `[1, 3)` and completes on `M₂` at `4`; job `1`
runs on `M₁` at `1`, waits for the robot, is carried during `[3, 5)` and completes at `6`. -/
private theorem two_ten : RobotFlowShopUnitReleaseTotalCompletionFeasible ([(0, 2), (0, 2)], 10) :=
    by
  refine ⟨![![0, 1], ![3, 5]], ![1, 3], ?_, by decide, by decide⟩
  unfold IsUnitRobotFlowShopSchedule UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
      SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule
  decide

/-- The two jobs with total completion bound `10` are accepted. -/
example : robotFlowShopUnitReleaseTotalCompletionDec (bitEncode (([(0, 2), (0, 2)], 10) :
    UnitFlowShopTransportationDelaysReleaseTimesInstance)) = true := by
  simp [robotFlowShopUnitReleaseTotalCompletionDec, bitDecode_bitEncode, WellFormed, two_ten]

/-- Both transports start at `1` or later and the robot carries one job at a time, so the jobs
complete at `4` and `6` at the earliest, `10` in total: bound `9` is rejected. -/
example : robotFlowShopUnitReleaseTotalCompletionDec (bitEncode (([(0, 2), (0, 2)], 9) :
    UnitFlowShopTransportationDelaysReleaseTimesInstance)) = false := by
  have hf : ¬ RobotFlowShopUnitReleaseTotalCompletionFeasible ([(0, 2), (0, 2)], 9) := by
    rintro ⟨σ, ρ, ⟨-, hr, hd⟩, -, hc⟩
    have r0 := hr ⟨0, by decide⟩
    have r1 := hr ⟨1, by decide⟩
    have d := hd ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    simp [delay] at r0 r1 d
    change ∑ j : Fin 2, (σ 1 j + 1) ≤ 9 at hc
    simp [Fin.sum_univ_two] at hc
    omega
  simp [robotFlowShopUnitReleaseTotalCompletionDec, bitDecode_bitEncode, hf]

/-- A job released at `5` completes at `7` at the earliest: bound `7` is met, `6` is not. -/
example : RobotFlowShopUnitReleaseTotalCompletionFeasible ([(5, 0)], 7) ∧
    ¬ RobotFlowShopUnitReleaseTotalCompletionFeasible ([(5, 0)], 6) := by
  refine ⟨⟨![![5], ![6]], ![6], ?_, by decide, by decide⟩, ?_⟩
  · unfold IsUnitRobotFlowShopSchedule UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
        SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule
    decide
  rintro ⟨σ, ρ, ⟨⟨-, ht⟩, -, -⟩, hrel, hc⟩
  have t := ht ⟨0, by decide⟩
  have r := hrel ⟨0, by decide⟩
  simp [delay, releaseDate] at t r
  change ∑ j : Fin 1, (σ 1 j + 1) ≤ 6 at hc
  simp at hc
  omega

/-- Every instance is well formed. -/
example (i : UnitFlowShopTransportationDelaysReleaseTimesInstance) : WellFormed i := trivial

/-- A lone continuation bit is a truncated instance encoding. -/
example : robotFlowShopUnitReleaseTotalCompletionDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopTransportationDelaysReleaseTimesInstance) [true] = none :=
      rfl
  simp [robotFlowShopUnitReleaseTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletion
