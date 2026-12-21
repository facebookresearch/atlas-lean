/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardinessRobotFlowShopUnitWeightedTardinessMemNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardiness

open BitstringEncoding (bitEncode)

private def instanceWithBound (bound : ℕ) : RobotFlowShopUnitWeightedTardinessInstance :=
  ([(2, 3, 2), (2, 5, 3)], bound)

-- The two transports are sequential.
private theorem schedule :
    IsUnitRobotFlowShopSchedule (n := 2) ![2, 2] ![![0, 1], ![3, 5]] ![1, 3] := by
  unfold IsUnitRobotFlowShopSchedule UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
    SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule Function.Injective
  decide

private theorem transportTime_eq (b : ℕ) :
    transportTime (instanceWithBound b) = ![2, 2] := by
  funext j
  obtain ⟨_ | _ | k, hk⟩ := j
  · rfl
  · rfl
  · exact absurd hk (by simp [instanceWithBound])

-- The respective tardiness costs are 2 and 3.
private theorem accepts :
    robotFlowShopUnitWeightedTardinessDec (bitEncode (instanceWithBound 5)) = true := by
  have hf : RobotFlowShopUnitWeightedTardinessFeasible (instanceWithBound 5) := by
    refine ⟨![![0, 1], ![3, 5]], ![1, 3], ?_, by decide⟩
    rw [transportTime_eq]
    exact schedule
  simp [robotFlowShopUnitWeightedTardinessDec, WellFormed, hf]

-- A truncated first field is rejected.
private theorem rejectsMalformed : robotFlowShopUnitWeightedTardinessDec [true] = false := by
  have h : BitstringEncoding.bitDecode (α := RobotFlowShopUnitWeightedTardinessInstance) [true] =
      none := rfl
  simp [robotFlowShopUnitWeightedTardinessDec, h]

private theorem rejectsTightBound :
    robotFlowShopUnitWeightedTardinessDec (bitEncode (instanceWithBound 1)) = false := by
  have hf : ¬ RobotFlowShopUnitWeightedTardinessFeasible (instanceWithBound 1) := by
    rintro ⟨σ, ρ, ⟨-, hr, -⟩, hc⟩
    have hstart := hr ⟨0, Nat.zero_lt_two⟩
    have hterm := Finset.single_le_sum (f := fun k =>
      weight (instanceWithBound 1) k * (σ 1 k + 1 - dueDate (instanceWithBound 1) k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, Nat.zero_lt_two⟩)
    have hcost := hterm.trans hc
    change 2 * (σ 1 ⟨0, Nat.zero_lt_two⟩ + 1 - 3) ≤ 1 at hcost
    change σ 0 ⟨0, Nat.zero_lt_two⟩ + 1 ≤ ρ ⟨0, Nat.zero_lt_two⟩ ∧
      ρ ⟨0, Nat.zero_lt_two⟩ + 2 ≤ σ 1 ⟨0, Nat.zero_lt_two⟩ at hstart
    omega
  simp [robotFlowShopUnitWeightedTardinessDec, hf]

-- The same polynomial-time verifier supplies a bounded certificate for the feasible input
-- and has no bounded accepting certificate for either kind of rejected input.
example : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (instanceWithBound 5)).length ∧
      R (bitEncode (instanceWithBound 5), w)) ∧
    (¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode (instanceWithBound 1)).length ∧
      R (bitEncode (instanceWithBound 1), w)) ∧
    (¬ ∃ w : List Bool, w.length ≤ p.eval 1 ∧ R ([true], w)) := by
  obtain ⟨p, R, hp, hR⟩ := robotFlowShopUnitWeightedTardiness_mem_NP
  refine ⟨p, R, hp, (hR _).mp accepts, ?_, ?_⟩
  · intro h
    simpa [rejectsTightBound] using (hR _).mpr h
  · intro h
    have hr := (hR [true]).mpr h
    simp [rejectsMalformed] at hr

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardiness
