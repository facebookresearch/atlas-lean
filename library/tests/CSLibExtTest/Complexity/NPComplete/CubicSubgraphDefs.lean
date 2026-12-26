/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CubicSubgraphDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CubicSubgraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CubicSubgraphInstance) :
    cubicSubgraphDec (bitEncode i) = true ↔ WellFormed i ∧ CubicSubgraphFeasible i := by
  simp [cubicSubgraphDec, bitDecode_bitEncode]

/-- The complete graph on four vertices. -/
private abbrev k4 : CubicSubgraphInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

/-- The triangle. -/
private abbrev triangle : CubicSubgraphInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The graph of `k4` is complete. -/
private theorem k4_graph : Graph k4 = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- `K₄` itself is cubic: every vertex has the three others as neighbors. -/
private theorem k4_feasible : CubicSubgraphFeasible k4 := by
  classical
  refine ⟨⊤, by rw [k4_graph], ⟨s(0, 1), by simp⟩, fun v => .inr ?_⟩
  have h := (SimpleGraph.IsRegularOfDegree.top (V := Fin 4)) v
  rw [show (3 : ℕ) = Fintype.card (Fin 4) - 1 by simp]
  convert h

/-- The decision problem accepts `K₄`. -/
example : cubicSubgraphDec (bitEncode k4) = true := by
  have hw : WellFormed k4 := by unfold WellFormed; decide
  simp [cubicSubgraphDec, bitDecode_bitEncode, hw, k4_feasible]

/-- A subgraph of the triangle with an edge has a vertex of degree `1` or `2`, never `3`. -/
private theorem triangle_infeasible : ¬ CubicSubgraphFeasible triangle := by
  classical
  rintro ⟨H, -, ⟨e, he⟩, hdeg⟩
  induction e using Sym2.ind with
  | mk u v =>
    have hpos : 0 < H.degree u := H.degree_pos_iff_exists_adj u |>.mpr ⟨v, he⟩
    have hlt := H.degree_lt_card_verts u
    simp only [Fintype.card_fin] at hlt
    rcases hdeg u with h | h
    · rw [h] at hpos; exact absurd hpos (lt_irrefl 0)
    · rw [h] at hlt; exact absurd hlt (lt_irrefl 3)

/-- It rejects the well-formed triangle. -/
example : WellFormed triangle ∧ cubicSubgraphDec (bitEncode triangle) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [cubicSubgraphDec, bitDecode_bitEncode, triangle_infeasible]⟩

/-- The subgraph must have an edge: the empty subgraph of the triangle has all degrees `0`
but is not a witness. -/
example : ¬ (⊥ : SimpleGraph (Fin 3)).edgeSet.Nonempty := by simp

/-- Malformed but feasible: `K₄` with an edge listed twice has the same cubic graph; the
decision problem rejects it only through `WellFormed`. -/
example :
    CubicSubgraphFeasible (4, [(0, 1), (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) ∧
    cubicSubgraphDec (bitEncode ((4, [(0, 1), (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) :
      CubicSubgraphInstance)) = false := by
  have hw : ¬ WellFormed (4, [(0, 1), (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) := by
    unfold WellFormed; decide
  have hg : Graph (4, [(0, 1), (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) = Graph k4 := by
    ext u v
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨?_, by simp [cubicSubgraphDec, bitDecode_bitEncode, hw]⟩
  unfold CubicSubgraphFeasible
  rw [hg]
  exact k4_feasible

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cubicSubgraphDec [true] = false := by
  have h : bitDecode (α := CubicSubgraphInstance) [true] = none := rfl
  simp [cubicSubgraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.CubicSubgraph
