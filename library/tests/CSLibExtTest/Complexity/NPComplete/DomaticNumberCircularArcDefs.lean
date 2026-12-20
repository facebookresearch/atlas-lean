/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DomaticNumberCircularArcDefs

namespace MetaMathlibExt.Complexity.NPComplete.DomaticNumberCircularArc

open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : DomaticNumber.DomaticNumberInstance) :
    domaticNumberCircularArcDec (bitEncode i) = true ↔
      WellFormed i ∧ DomaticNumber.DomaticNumberFeasible i := by
  simp [domaticNumberCircularArcDec, bitDecode_bitEncode]

/-- The edge is the intersection graph of the arcs `(0, 0)` and `(0, 1)` on two points. -/
private theorem edge_arcs :
    IsCircularArcGraph ((2, [(0, 1)], 2) : DomaticNumber.DomaticNumberInstance) := by
  refine ⟨2, fun v => if (v : ℕ) = 0 then (0, 0) else (0, 1), by decide, ?_⟩
  simp only [DomaticNumber.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  unfold CircularArcColoring.OnArc
  decide

/-- Two isolated vertices are the intersection graph of the disjoint arcs `(0, 0)` and `(1, 1)`.
-/
private theorem isolated_arcs :
    IsCircularArcGraph ((2, [], 2) : DomaticNumber.DomaticNumberInstance) := by
  refine ⟨2, fun v => if (v : ℕ) = 0 then (0, 0) else (1, 1), by decide, ?_⟩
  simp only [DomaticNumber.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  unfold CircularArcColoring.OnArc
  decide

/-- Each endpoint of an edge dominates the edge, so the two singletons are a domatic partition. -/
private theorem edge_feasible :
    DomaticNumber.DomaticNumberFeasible
      ((2, [(0, 1)], 2) : DomaticNumber.DomaticNumberInstance) := by
  refine ⟨2, le_rfl, fun v => v, fun j => ?_⟩
  unfold SimpleGraph.IsDominating
  simp only [Set.mem_ofPred_eq, DomaticNumber.Graph, Cslib.Complexity.Karp.edgeGraph,
    SimpleGraph.fromRel_adj]
  revert j
  decide

/-- The decision problem accepts the edge, a circular-arc graph, with bound `2`. -/
example : domaticNumberCircularArcDec
    (bitEncode ((2, [(0, 1)], 2) : DomaticNumber.DomaticNumberInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 2) : DomaticNumber.DomaticNumberInstance) :=
    ⟨by unfold DomaticNumber.WellFormed; decide, edge_arcs⟩
  simp [domaticNumberCircularArcDec, bitDecode_bitEncode, hw, edge_feasible]

/-- Without edges a dominating set contains every vertex, so two disjoint ones do not exist. -/
private theorem isolated_infeasible :
    ¬ DomaticNumber.DomaticNumberFeasible ((2, [], 2) : DomaticNumber.DomaticNumberInstance) := by
  rintro ⟨k, hk, c, h⟩
  change 2 ≤ k at hk
  obtain ⟨j, hj⟩ : ∃ j : Fin k, c 0 ≠ j := by
    by_cases h0 : (c 0 : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => h0 (congrArg Fin.val e)⟩
  rcases h j 0 with h1 | ⟨u, -, hu⟩
  · exact hj h1
  · simp [DomaticNumber.Graph, Cslib.Complexity.Karp.edgeGraph] at hu

/-- The decision problem rejects the well-formed isolated pair with bound `2`. -/
example : WellFormed ((2, [], 2) : DomaticNumber.DomaticNumberInstance) ∧
    domaticNumberCircularArcDec
      (bitEncode ((2, [], 2) : DomaticNumber.DomaticNumberInstance)) = false := by
  refine ⟨⟨by unfold DomaticNumber.WellFormed; decide, isolated_arcs⟩, ?_⟩
  simp [domaticNumberCircularArcDec, bitDecode_bitEncode, isolated_infeasible]

/-- An arc representation must reproduce non-adjacency too: two arcs through point `0` do not
represent two isolated vertices. -/
example : ¬ ((DomaticNumber.Graph ((2, [], 2) : DomaticNumber.DomaticNumberInstance)).Adj 0 1 ↔
    ∃ p < 2, CircularArcColoring.OnArc (0, 0) p ∧ CircularArcColoring.OnArc (0, 1) p) := by
  simp only [DomaticNumber.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  unfold CircularArcColoring.OnArc
  decide

/-- The parent's conditions still apply: bound `3` on two vertices is malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], 3) : DomaticNumber.DomaticNumberInstance) :=
  fun h => absurd h.1 (by unfold DomaticNumber.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : domaticNumberCircularArcDec [true] = false := by
  have h : bitDecode (α := DomaticNumber.DomaticNumberInstance) [true] = none := rfl
  simp [domaticNumberCircularArcDec, h]

end MetaMathlibExt.Complexity.NPComplete.DomaticNumberCircularArc
