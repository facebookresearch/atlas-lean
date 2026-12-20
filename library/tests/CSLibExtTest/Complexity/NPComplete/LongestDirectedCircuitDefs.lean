/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LongestDirectedCircuitDefs

namespace MetaMathlibExt.Complexity.NPComplete.LongestDirectedCircuit

open Cslib.Algorithms.Lean (DirectedAdjacency)
open Cslib.Algorithms.Lean.TopologicalSort (DirectedCycleIn)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The two-cycle `0 → 1` of length `1` and `1 → 0` of length `2`, with bound `K`. -/
private abbrev swap (K : ℕ) : LongestDirectedCircuitInstance := (2, [(0, 1, 1), (1, 0, 2)], K)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : LongestDirectedCircuitInstance) :
    longestDirectedCircuitDec (bitEncode i) = true ↔
      WellFormed i ∧ LongestDirectedCircuitFeasible i := by
  simp [longestDirectedCircuitDec, bitDecode_bitEncode]

/-- The weight closes the circuit: `[0, 1]` is weighed along `0, 1, 0`. -/
example : Cslib.Algorithms.Lean.DirectedAdjacency.pathWeight (arcLength (swap 3))
    ([0, 1] ++ [0, 1].take 1) = 3 := by
  decide

/-- The two-cycle `0, 1` is a directed cycle of total length `3`. -/
private theorem swap3_feasible : LongestDirectedCircuitFeasible (swap 3) :=
  ⟨[0, 1], by unfold DirectedCycleIn DirectedAdjacency.Edge; decide, by decide⟩

/-- The decision problem accepts the two-cycle with bound `3`. -/
example : longestDirectedCircuitDec (bitEncode (swap 3)) = true := by
  have hw : WellFormed (swap 3) := by unfold WellFormed; decide
  simp [longestDirectedCircuitDec, bitDecode_bitEncode, hw, swap3_feasible]

/-- Without loops no single vertex is a directed cycle. -/
private theorem swap_no_loop :
    ∀ a : Fin 2, ¬ DirectedCycleIn (Graph (swap 4)) (Graph (swap 4)).vertices [a] := by
  unfold DirectedCycleIn DirectedAdjacency.Edge
  decide

/-- Every directed cycle through both vertices weighs `3`. -/
private theorem swap_two_weight : ∀ a b : Fin 2,
    DirectedCycleIn (Graph (swap 4)) (Graph (swap 4)).vertices [a, b] →
      Cslib.Algorithms.Lean.DirectedAdjacency.pathWeight (arcLength (swap 4)) [a, b, a] ≤ 3 := by
  unfold DirectedCycleIn DirectedAdjacency.Edge
  decide

/-- Both circuits of the two-cycle weigh `3`, below the bound `4`. -/
private theorem swap4_infeasible : ¬ LongestDirectedCircuitFeasible (swap 4) := by
  rintro ⟨c, hc, hK⟩
  have hlen : c.length ≤ 2 := by simpa using hc.2.1.length_le_card
  match c, hc, hK, hlen with
  | [a], hc, _, _ => exact swap_no_loop a hc
  | [a, b], hc, hK, _ =>
    have := swap_two_weight a b hc
    change 4 ≤ _ at hK
    simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append] at hK
    omega

/-- The decision problem rejects the well-formed two-cycle with bound `4`. -/
example : WellFormed (swap 4) ∧ longestDirectedCircuitDec (bitEncode (swap 4)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [longestDirectedCircuitDec, bitDecode_bitEncode, swap4_infeasible]

/-- A loop of length `5` is a directed cycle on its own, so feasibility alone holds. -/
private theorem loop_feasible :
    LongestDirectedCircuitFeasible ((1, [(0, 0, 5)], 5) : LongestDirectedCircuitInstance) :=
  ⟨[0], by unfold DirectedCycleIn DirectedAdjacency.Edge; decide, by decide⟩

/-- Well-formedness forbids loops, so the decision problem rejects it. -/
example : ¬ WellFormed ((1, [(0, 0, 5)], 5) : LongestDirectedCircuitInstance) ∧
    longestDirectedCircuitDec
      (bitEncode ((1, [(0, 0, 5)], 5) : LongestDirectedCircuitInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0, 5)], 5) : LongestDirectedCircuitInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [longestDirectedCircuitDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `0`, a repeated arc, and an arc of length `0`. -/
example : ¬ WellFormed (swap 0) ∧
    ¬ WellFormed ((2, [(0, 1, 1), (0, 1, 2)], 1) : LongestDirectedCircuitInstance) ∧
    ¬ WellFormed ((2, [(0, 1, 0)], 1) : LongestDirectedCircuitInstance) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : longestDirectedCircuitDec [true] = false := by
  have h : bitDecode (α := LongestDirectedCircuitInstance) [true] = none := rfl
  simp [longestDirectedCircuitDec, h]

end MetaMathlibExt.Complexity.NPComplete.LongestDirectedCircuit
