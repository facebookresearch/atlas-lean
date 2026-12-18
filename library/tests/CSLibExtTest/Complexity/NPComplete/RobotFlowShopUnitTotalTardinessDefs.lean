/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardinessDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardiness

open RobotFlowShopUnitWeightedTardiness (IsUnitRobotFlowShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : RobotFlowShopUnitTotalTardinessInstance) :
    robotFlowShopUnitTotalTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ RobotFlowShopUnitTotalTardinessFeasible i := by
  simp [robotFlowShopUnitTotalTardinessDec, bitDecode_bitEncode]

/-- Job `0` runs on `M₁` at `0`, is carried during `[1, 3)` and runs on `M₂` at `3`; job `1` runs
on `M₁` at `1`, waits for the robot, is carried during `[3, 5)` and runs on `M₂` at `5`. -/
private theorem two_feasible : RobotFlowShopUnitTotalTardinessFeasible ([(2, 4), (2, 6)], 0) := by
  refine ⟨![![0, 1], ![3, 5]], ![1, 3], ?_, by decide⟩
  unfold IsUnitRobotFlowShopSchedule UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
      SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule
  decide

/-- The two jobs with that schedule are accepted. -/
example : robotFlowShopUnitTotalTardinessDec
    (bitEncode (([(2, 4), (2, 6)], 0) : RobotFlowShopUnitTotalTardinessInstance)) = true := by
  simp [robotFlowShopUnitTotalTardinessDec, bitDecode_bitEncode, two_feasible, WellFormed]

/-- Both transports start at `1` or later and the robot carries one job at a time, so one job
reaches `M₂` at `5` or later and completes after its due date: rejected. -/
example : robotFlowShopUnitTotalTardinessDec
    (bitEncode (([(2, 4), (2, 5)], 0) : RobotFlowShopUnitTotalTardinessInstance)) = false := by
  have hf : ¬ RobotFlowShopUnitTotalTardinessFeasible ([(2, 4), (2, 5)], 0) := by
    rintro ⟨σ, ρ, ⟨-, hr, hd⟩, hc⟩
    have r0 := hr ⟨0, by decide⟩
    have r1 := hr ⟨1, by decide⟩
    have d := hd ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    simp [transportTime] at r0 r1 d
    have t0 :=
        (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by decide⟩)).trans hc
    have t1 :=
        (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ ⟨1, by decide⟩)).trans hc
    simp [dueDate] at t0 t1
    omega
  simp [robotFlowShopUnitTotalTardinessDec, bitDecode_bitEncode, hf]

/-- Without the robot the jobs could reach `M₂` at `3` and `4` and meet both due dates: the
delays-only schedule is a unit flow-shop schedule, so the rejection above is the robot's doing. -/
example : UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
    (transportTime (([(2, 4), (2, 5)], 0) : RobotFlowShopUnitTotalTardinessInstance))
    ![![0, 1], ![3, 4]] ∧
    ∑ j : Fin 2, (![![0, 1], ![3, 4]] 1 j + 1 -
      dueDate (([(2, 4), (2, 5)], 0) : RobotFlowShopUnitTotalTardinessInstance) j) = 0 := by
  refine ⟨?_, by decide⟩
  unfold UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
    SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule
  decide

/-- Tardiness is truncated at `0`: an early job does not offset a late one. -/
example : ¬ RobotFlowShopUnitTotalTardinessFeasible ([(0, 9), (0, 0)], 0) := by
  rintro ⟨σ, ρ, -, hc⟩
  have t1 :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ ⟨1, by decide⟩)).trans hc
  simp [dueDate] at t1

/-- Every instance is well formed. -/
example (i : RobotFlowShopUnitTotalTardinessInstance) : WellFormed i := trivial

/-- A lone continuation bit is a truncated instance encoding. -/
example : robotFlowShopUnitTotalTardinessDec [true] = false := by
  have h : bitDecode (α := RobotFlowShopUnitTotalTardinessInstance) [true] = none := rfl
  simp [robotFlowShopUnitTotalTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardiness
