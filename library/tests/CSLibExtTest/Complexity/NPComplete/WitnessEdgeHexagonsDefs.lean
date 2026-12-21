/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WitnessEdgeHexagonsDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.WitnessEdgeHexagons

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : WitnessEdgeHexagonsInstance) :
    witnessEdgeHexagonsDec (bitEncode i) = true ↔ WellFormed i ∧ WitnessEdgeHexagonsFeasible i := by
  simp [witnessEdgeHexagonsDec, bitDecode_bitEncode]

/-- A `2 × 2` grid of vertices with a start circle at `(0, 0)`, an end cap at `(0, 1)`, the mark
`m` at `(1, 1)`, and no hexagons. -/
private abbrev square (m : ℕ) : WitnessEdgeHexagonsInstance :=
  ([[1, 2], [0, m]], [[false], [false]], [[false, false]])

/-- `mark` reads the vertex marks row by row, and is `0` outside the grid. -/
example : mark (square 0) 0 1 = 2 ∧ mark (square 0) 5 5 = 0 := by decide

/-- Stepping from the start circle to the end cap solves the puzzle. -/
private theorem feasible_square (m : ℕ) : WitnessEdgeHexagonsFeasible (square m) := by
  have hadj : (gridGraph (square m)).Adj (⟨0, Nat.zero_lt_two⟩, ⟨0, Nat.zero_lt_two⟩)
      (⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩) := by
    simp [gridGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
  refine ⟨_, _, Or.inl rfl, Or.inl rfl, .cons hadj .nil,
    SimpleGraph.Walk.IsPath.cons .nil (by simp [Fin.ext_iff]), fun u v h => ?_⟩
  exfalso
  rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;>
  · obtain ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ := u
    have hr' : r < 2 := hr
    have hc' : c < 2 := hc
    interval_cases r <;> interval_cases c <;> simp at h

/-- The decision problem accepts the square with an empty mark at `(1, 1)`. -/
example : witnessEdgeHexagonsDec (bitEncode (square 0)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed IsEnd IsStart; decide, feasible_square 0⟩

/-- The mark `4` is malformed, although the same path solves the puzzle. -/
example :
    WitnessEdgeHexagonsFeasible (square 4) ∧
      witnessEdgeHexagonsDec (bitEncode (square 4)) = false := by
  have hw : ¬ WellFormed (square 4) := fun h => absurd (h.2.2.1 [0, 4] (by simp)).2 (by decide)
  exact ⟨feasible_square 4, by simp [witnessEdgeHexagonsDec, bitDecode_bitEncode, hw]⟩

/-- A grid with a single column of vertices is malformed. -/
example : ¬ WellFormed (([[1], [2]], [[], []], [[false]]) : WitnessEdgeHexagonsInstance) :=
  fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : witnessEdgeHexagonsDec [true] = false := by
  have h : bitDecode (α := WitnessEdgeHexagonsInstance) [true] = none := rfl
  simp [witnessEdgeHexagonsDec, h]

end MetaMathlibExt.Complexity.NPComplete.WitnessEdgeHexagons
