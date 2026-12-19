/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.VehicleSchedulingOnTreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.VehicleSchedulingOnTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The root `0` and one child `1`, reached in time `f` and left in time `b`; no release or
handling times; bound `K`. -/
private abbrev edge (f b K : ℕ) : VehicleSchedulingOnTreeInstance :=
  ([(0, f, b)], [(0, 0), (0, 0)], K)

example (i : VehicleSchedulingOnTreeInstance) :
    vehicleSchedulingOnTreeDec (bitEncode i) = true ↔
      WellFormed i ∧ VehicleSchedulingOnTreeFeasible i := by
  simp [vehicleSchedulingOnTreeDec, bitDecode_bitEncode]

/-- The tree edge joins the root and vertex `1`. -/
private theorem edge_adj (f b K : ℕ) : (Graph (edge f b K)).Adj 0 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- `travel` charges the forward time away from the root and the backward time towards it. -/
example : travel (edge 2 5 7) 0 1 = 2 ∧ travel (edge 2 5 7) 1 0 = 5 := ⟨rfl, rfl⟩

/-- Visiting the root and then vertex `1` and returning takes `f + b`, here `2 + 5 = 7`. -/
private theorem edge_feasible (f b : ℕ) : VehicleSchedulingOnTreeFeasible (edge f b (f + b)) := by
  refine ⟨Equiv.refl _, fun v => if (v : ℕ) = 0 then 0 else f, fun v => ?_,
    ⟨.nil, .nil, by simp [pathTime]⟩, fun k hk => ?_, ?_⟩
  · have : release (edge f b (f + b)) v = 0 := by
      unfold release; fin_cases v <;> rfl
    omega
  · obtain ⟨k, hk'⟩ := k
    obtain rfl : k = 0 := by simp at hk; omega
    refine ⟨.cons (edge_adj f b _) .nil, by simp, ?_⟩
    simp [pathTime, travel, handling]
  · refine ⟨.cons (edge_adj f b _).symm .nil, by simp, ?_⟩
    simp [pathTime, travel, handling]

/-- A single vertex released at time `5` cannot be handled by time `3`. -/
private theorem late_infeasible :
    ¬ VehicleSchedulingOnTreeFeasible (([], [(5, 0)], 3) : VehicleSchedulingOnTreeInstance) := by
  rintro ⟨π, S, hr, -, -, p, -, hp⟩
  have h3 : S (π (Fin.last _)) ≤ 3 :=
    le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hp
  have hπ : π (Fin.last _) = 0 :=
    Fin.ext (by simp)
  rw [hπ] at h3
  have h5 := hr 0
  change 5 ≤ S 0 at h5
  omega

/-- The decision problem accepts the encoding of the edge with times `2` and `5` and bound `7`. -/
example : vehicleSchedulingOnTreeDec (bitEncode (edge 2 5 7)) = true := by
  have hw : WellFormed (edge 2 5 7) := by unfold WellFormed; decide
  simp [vehicleSchedulingOnTreeDec, bitDecode_bitEncode, hw, edge_feasible 2 5]

/-- With symmetric times `2` and `2` the same tour meets the bound `4`. -/
example : vehicleSchedulingOnTreeDec (bitEncode (edge 2 2 4)) = true := by
  have hw : WellFormed (edge 2 2 4) := by unfold WellFormed; decide
  simp [vehicleSchedulingOnTreeDec, bitDecode_bitEncode, hw, edge_feasible 2 2]

/-- It rejects the encoding of a well-formed instance whose release time is past the bound. -/
example : WellFormed (([], [(5, 0)], 3) : VehicleSchedulingOnTreeInstance) ∧
    vehicleSchedulingOnTreeDec
      (bitEncode (([], [(5, 0)], 3) : VehicleSchedulingOnTreeInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [vehicleSchedulingOnTreeDec, bitDecode_bitEncode, late_infeasible]

/-- Malformed: the parent of vertex `1` must be the root. -/
example : ¬ WellFormed (([(1, 1, 1)], [(0, 0), (0, 0)], 5) : VehicleSchedulingOnTreeInstance) := by
  unfold WellFormed; decide

/-- Malformed: one task per vertex is required, and so is a positive bound. -/
example : ¬ WellFormed (([(0, 1, 1)], [(0, 0)], 5) : VehicleSchedulingOnTreeInstance) ∧
    ¬ WellFormed (([], [(0, 0)], 0) : VehicleSchedulingOnTreeInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : vehicleSchedulingOnTreeDec [true] = false := by
  have h : bitDecode (α := VehicleSchedulingOnTreeInstance) [true] = none := rfl
  simp [vehicleSchedulingOnTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.VehicleSchedulingOnTree
