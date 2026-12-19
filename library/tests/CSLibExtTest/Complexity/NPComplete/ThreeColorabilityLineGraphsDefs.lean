/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityLineGraphsDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-- The claw `K_{1,3}`: center `0` and leaves `1, 2, 3`. -/
private abbrev claw : ThreeColorabilityLineGraphsInstance := (4, [(0, 1), (0, 2), (0, 3)])

private theorem claw_adj (u v : Fin 4) :
    (Graph (withThreeColors claw)).Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The claw is not a line graph. In `L(H)` the center would be an edge `e` of `H`, and each of
the three leaves an edge sharing an endpoint with `e`; two of them share the same endpoint, so
they are adjacent in `L(H)`, while distinct leaves of the claw are not adjacent. -/
private theorem claw_not_isLineGraph :
    ¬ MetaMathlibExt.SimpleGraph.IsLineGraph (Graph (withThreeColors claw)) := by
  rintro ⟨k, H, ⟨e⟩⟩
  have meet : ∀ i : Fin 4, i ≠ 0 →
      ∃ v, v ∈ (e 0 : Sym2 (Fin k)) ∧ v ∈ (e i : Sym2 (Fin k)) := by
    intro i hi
    have h : (Graph (withThreeColors claw)).Adj 0 i := (claw_adj 0 i).2 ⟨hi.symm, Or.inl rfl⟩
    exact (SimpleGraph.lineGraph_adj_iff_exists.1 (e.map_adj_iff.2 h)).2
  have apart : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ v,
      v ∈ (e i : Sym2 (Fin k)) → v ∈ (e j : Sym2 (Fin k)) → False := by
    intro i j hi hj hij v hvi hvj
    have hne : e i ≠ e j := fun h => hij (e.injective h)
    have hadj := e.map_adj_iff.1 (SimpleGraph.lineGraph_adj_iff_exists.2 ⟨hne, v, hvi, hvj⟩)
    exact ((claw_adj i j).1 hadj).2.elim hi hj
  obtain ⟨a, ha, ha1⟩ := meet 1 (by decide)
  obtain ⟨b, hb, hb2⟩ := meet 2 (by decide)
  obtain ⟨c, hc, hc3⟩ := meet 3 (by decide)
  by_cases hab : a = b
  · subst hab; exact apart 1 2 (by decide) (by decide) (by decide) a ha1 hb2
  have hz : (e 0 : Sym2 (Fin k)) = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩
  rw [hz, Sym2.mem_iff] at hc
  rcases hc with rfl | rfl
  · exact apart 1 3 (by decide) (by decide) (by decide) c ha1 hc3
  · exact apart 2 3 (by decide) (by decide) (by decide) c hb2 hc3

/-- The claw is bipartite, so it is 3-colorable, but it is not a line graph: the decision problem
rejects it. -/
example : ThreeColorabilityLineGraphsFeasible claw ∧
    threeColorabilityLineGraphsDec (bitEncode claw) = false := by
  have hf : ThreeColorabilityLineGraphsFeasible claw := by
    have h2 : (Graph (withThreeColors claw)).Colorable 2 :=
      ⟨SimpleGraph.Coloring.mk (fun v => if v = 0 then 0 else 1) fun {u v} h => by
        rcases (claw_adj u v).1 h with ⟨hne, rfl | rfl⟩ <;> simp_all [eq_comm]⟩
    exact h2.mono (by decide)
  have hw : ¬ WellFormed claw := fun h => claw_not_isLineGraph h.2
  exact ⟨hf, by simp [threeColorabilityLineGraphsDec, bitDecode_bitEncode, hw]⟩

/-- The graph with no vertices is the line graph of the graph with no vertices, and is
3-colorable. -/
example : threeColorabilityLineGraphsDec
    (bitEncode ((0, []) : ThreeColorabilityLineGraphsInstance)) = true := by
  have hw : WellFormed ((0, []) : ThreeColorabilityLineGraphsInstance) := by
    refine ⟨by unfold GraphColoring.WellFormed; decide, 0, ⊥, ⟨?_⟩⟩
    exact { toEquiv := Equiv.equivOfIsEmpty _ _, map_rel_iff' := fun {a} => a.elim0 }
  have hf : ThreeColorabilityLineGraphsFeasible ((0, []) : ThreeColorabilityLineGraphsInstance) :=
    ⟨SimpleGraph.Coloring.mk (fun v => v.elim0) fun {u} => u.elim0⟩
  simp [threeColorabilityLineGraphsDec, bitDecode_bitEncode, hw, hf]

/-- A self-loop is malformed, as in GRAPH COLORING. -/
example : ¬ WellFormed ((1, [(0, 0)]) : ThreeColorabilityLineGraphsInstance) := by
  rintro ⟨h, -⟩
  revert h
  unfold GraphColoring.WellFormed
  decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : threeColorabilityLineGraphsDec [true] = false := by
  have h : bitDecode (α := ThreeColorabilityLineGraphsInstance) [true] = none := rfl
  simp [threeColorabilityLineGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs
