/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.JointReplenishmentDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.JointReplenishment

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- One period, one item with demand `1`, holding cost `1`, minor cost `1`, major cost `1`, and
the bound `B`. -/
private abbrev single (B : ℕ) : JointReplenishmentInstance := (1, [[1]], [1], [1], 1, B)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : JointReplenishmentInstance) :
    jointReplenishmentDec (bitEncode i) = true ↔
      WellFormed i ∧ JointReplenishmentFeasible i := by
  simp [jointReplenishmentDec, bitDecode_bitEncode]

/-- A missing demand, holding cost or minor cost reads as `0` (`List.getD`). -/
example : demand (single 2) 0 5 = 0 ∧ demand (single 2) 3 0 = 0 ∧ holdingCost (single 2) 1 = 0 ∧
    minorCost (single 2) 1 = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- Ordering the one unit costs the major and the minor cost and holds no stock: total `2`. -/
private theorem single_two_feasible : JointReplenishmentFeasible (single 2) :=
  ⟨fun _ _ => 1, by decide, by decide⟩

/-- The demand forces an order in period `0`, which costs the major and the minor cost. -/
private theorem single_one_infeasible : ¬ JointReplenishmentFeasible (single 1) := by
  rintro ⟨x, hd, hc⟩
  have hx : x (0 : Fin 1) (0 : Fin 1) ≠ 0 := by
    intro h0
    have h := hd (0 : Fin 1) (0 : Fin 1)
    unfold demanded ordered at h
    change ∑ s ∈ Finset.univ.filter (· ≤ (0 : Fin 1)), demand (single 1) 0 s ≤
      ∑ s ∈ Finset.univ.filter (· ≤ (0 : Fin 1)), x (0 : Fin 1) s at h
    simp [h0, demand] at h
  unfold planCost at hc
  change (∑ t : Fin 1, if ∃ a : Fin 1, x a t ≠ 0 then 1 else 0) +
    (∑ a : Fin 1, ∑ t : Fin 1, if x a t ≠ 0 then minorCost (single 1) a else 0) +
      (∑ a : Fin 1, ∑ t : Fin 1, holdingCost (single 1) a *
        (ordered (single 1) x a t - demanded (single 1) a t)) ≤ 1 at hc
  simp only [Fin.sum_univ_one] at hc
  split_ifs at hc with h1
  · change 1 + 1 + _ ≤ 1 at hc
    omega
  · exact h1 ⟨0, hx⟩

/-- Ordering ahead holds stock: two periods with demand `1` in the second, ordered in the
first, cost `1 + 1` for the order plus holding `1` in period `0`. -/
example : planCost (2, [[0, 1]], [1], [1], 1, 9) (fun _ t => if t.1 = 0 then 1 else 0) = 3 := by
  decide

/-- The decision problem accepts the encoding of `single 2`. -/
example : jointReplenishmentDec (bitEncode (single 2)) = true := by
  have hw : WellFormed (single 2) := by unfold WellFormed numItems; decide
  simp [jointReplenishmentDec, bitDecode_bitEncode, hw, single_two_feasible]

/-- It rejects the encoding of the well-formed instance `single 1`. -/
example : WellFormed (single 1) ∧ jointReplenishmentDec (bitEncode (single 1)) = false := by
  refine ⟨by unfold WellFormed numItems; decide, ?_⟩
  simp [jointReplenishmentDec, bitDecode_bitEncode, single_one_infeasible]

/-- Malformed but feasible: a demand row longer than the one period has its demand in period
`1` ignored, so ordering nothing costs `0`; the decision problem rejects the instance only
through `WellFormed`. -/
example : JointReplenishmentFeasible (1, [[0, 5]], [1], [1], 1, 0) ∧
    jointReplenishmentDec
      (bitEncode ((1, [[0, 5]], [1], [1], 1, 0) : JointReplenishmentInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[0, 5]], [1], [1], 1, 0) : JointReplenishmentInstance) := by
    unfold WellFormed numItems; decide
  refine ⟨⟨fun _ _ => 0, by decide, by decide⟩, ?_⟩
  simp [jointReplenishmentDec, bitDecode_bitEncode, hw]

/-- Malformed: a missing holding cost or a missing minor cost. -/
example : ¬ WellFormed ((1, [[1]], [], [1], 1, 2) : JointReplenishmentInstance) ∧
    ¬ WellFormed ((1, [[1]], [1], [], 1, 2) : JointReplenishmentInstance) := by
  unfold WellFormed numItems; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : jointReplenishmentDec [true] = false := by
  have h : bitDecode (α := JointReplenishmentInstance) [true] = none := rfl
  simp [jointReplenishmentDec, h]

end MetaMathlibExt.Complexity.NPComplete.JointReplenishment
