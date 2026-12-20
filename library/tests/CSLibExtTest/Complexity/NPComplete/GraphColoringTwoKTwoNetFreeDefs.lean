/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFreeDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    graphColoringTwoKTwoNetFreeDec (bitEncode i) = true ↔ WellFormed i ∧
        GraphColoring.GraphColoringFeasible i := by
  simp [graphColoringTwoKTwoNetFreeDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : GraphColoringInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A pattern with more vertices than the graph is not an induced subgraph of it. -/
private theorem not_indContained_of_card {a b : ℕ} (hab : b < a) (H : SimpleGraph (Fin a))
    (G : SimpleGraph (Fin b)) : ¬ H.IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- A pattern with two distinct non-adjacent vertices is not an induced subgraph of a complete
graph. -/
private theorem not_indContained_top {W : Type*} {n : ℕ} (H : SimpleGraph W) {x y : W}
    (hxy : x ≠ y) (hn : ¬ H.Adj x y) : ¬ H.IsIndContained (⊤ : SimpleGraph (Fin n)) := by
  rintro ⟨f⟩
  exact hn (f.map_rel_iff.mp ((SimpleGraph.top_adj _ _).2 (f.injective.ne hxy)))

/-- A complete graph on `k + 1` vertices has no proper coloring with `k` colors. -/
private theorem top_not_colorable (k : ℕ) : ¬ (⊤ : SimpleGraph (Fin (k + 1))).Colorable k := by
  rintro ⟨c⟩
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  exact c.valid ((SimpleGraph.top_adj a b).2 hab) he

/-- The complete graph on 3 vertices with `K` colors. -/
private abbrev triangle (K : ℕ) : GraphColoringInstance := (3, [(0, 1), (0, 2), (1, 2)], K)

/-- The graph of `triangle 0` is complete. -/
private theorem triangle_graph_zero : Graph (triangle 0) = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The graph of `triangle K` does not depend on `K`. -/
private theorem triangle_graph (K : ℕ) : Graph (triangle K) = ⊤ := triangle_graph_zero

/-- The complete graph on 4 vertices with `K` colors. -/
private abbrev k4 (K : ℕ) : GraphColoringInstance := (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3),
    (2, 3)], K)

/-- The graph of `k4 0` is complete. -/
private theorem k4_graph_zero : Graph (k4 0) = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The graph of `k4 K` does not depend on `K`. -/
private theorem k4_graph (K : ℕ) : Graph (k4 K) = ⊤ := k4_graph_zero

/-- The net with three colors. -/
private abbrev netInst : GraphColoringInstance := (6, [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2,
    5)], 3)

/-- Colors of the net: the triangle gets three colors, each pendant a color its neighbour lacks. -/
private def netCol : Fin 6 → Fin 3 := ![0, 1, 2, 1, 0, 0]

/-- The net is 3-colorable. -/
private theorem netInst_feasible : GraphColoring.GraphColoringFeasible netInst := by
  have key : ∀ u v : Fin 6, u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ netInst.2.1 ∨
      ((v : ℕ), (u : ℕ)) ∈ netInst.2.1) → netCol u ≠ netCol v := by decide
  exact ⟨SimpleGraph.Coloring.mk netCol fun {u v} h => key u v ((graph_adj _ _ _).1 h)⟩

/-- The net is an induced net of itself. -/
private theorem netInst_net : net.IsIndContained (Graph netInst) :=
  ⟨SimpleGraph.Embedding.refl⟩

/-- The pendant vertices `3` and `4` of the net are not adjacent. -/
private theorem net_not_adj : ¬ net.Adj 3 4 := by
  simp [net, Cslib.Complexity.Karp.edgeGraph]

/-- The triangle with three colors has too few vertices for an induced `2K₂` or net: the decision
problem accepts it. -/
example : graphColoringTwoKTwoNetFreeDec (bitEncode (triangle 3)) = true := by
  have hw : WellFormed (triangle 3) := by
    refine ⟨by unfold GraphColoring.WellFormed; decide, by decide, ?_,
      not_indContained_of_card (by decide) _ _⟩
    rintro ⟨f⟩
    have := Fintype.card_le_of_injective f f.injective
    simp at this
  have hf : GraphColoring.GraphColoringFeasible (triangle 3) :=
      (Graph (triangle 3)).colorable_of_fintype.mono (by simp)
  simp [graphColoringTwoKTwoNetFreeDec, bitDecode_bitEncode, hw, hf]

/-- `K_4` has no independent pair, so neither `2K₂` nor the net is induced in it, but it needs four
colors: the decision problem rejects three. -/
example : WellFormed (k4 3) ∧ graphColoringTwoKTwoNetFreeDec (bitEncode (k4 3)) = false := by
  have hw : WellFormed (k4 3) := by
    refine ⟨by unfold GraphColoring.WellFormed; decide, by decide, ?_, ?_⟩ <;> rw [k4_graph]
    · exact not_indContained_top _ (x := Sum.inl 0) (y := Sum.inr 0) (by simp) (by simp)
    · exact not_indContained_top _ (by decide : (3 : Fin 6) ≠ 4) net_not_adj
  have hf : ¬ GraphColoring.GraphColoringFeasible (k4 3) := by
    unfold GraphColoring.GraphColoringFeasible
    rw [k4_graph]
    exact top_not_colorable 3
  exact ⟨hw, by simp [graphColoringTwoKTwoNetFreeDec, bitDecode_bitEncode, hf]⟩

/-- Two disjoint edges with two colors. -/
private abbrev twoEdges : GraphColoringInstance := (4, [(0, 1), (2, 3)], 2)

/-- The first copy of `K₂` goes to `0, 1` and the second to `2, 3`. -/
private def place : Fin 2 ⊕ Fin 2 → Fin 4 := Sum.elim (fun a => ⟨a, by omega⟩)
  fun a => ⟨a + 2, by omega⟩

/-- Two disjoint edges are 2-colorable, but they form an induced `2K₂`: the decision problem
rejects them. -/
example : GraphColoring.GraphColoringFeasible twoEdges ∧
    graphColoringTwoKTwoNetFreeDec (bitEncode twoEdges) = false := by
  have hinj : Function.Injective place := by decide
  have hrel : ∀ a b, (Graph twoEdges).Adj (place a) (place b) ↔ twoKTwo.Adj a b := by
    rintro (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [place, graph_adj, SimpleGraph.pathGraph_adj]
  have hw : ¬ WellFormed twoEdges := fun h => h.2.2.1 ⟨⟨⟨place, hinj⟩, hrel _ _⟩⟩
  have key : ∀ u v : Fin 4, u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ twoEdges.2.1 ∨
      ((v : ℕ), (u : ℕ)) ∈ twoEdges.2.1) → u.val % 2 ≠ v.val % 2 := by decide
  refine ⟨⟨SimpleGraph.Coloring.mk (fun v => (⟨v.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2))
    fun {u v} h e => key u v ((graph_adj _ _ _).1 h) (congrArg Fin.val e)⟩,
    by simp [graphColoringTwoKTwoNetFreeDec, bitDecode_bitEncode, hw]⟩

/-- The net is 3-colorable, but it is an induced net of itself: the decision problem rejects it. -/
example : GraphColoring.GraphColoringFeasible netInst ∧
    graphColoringTwoKTwoNetFreeDec (bitEncode netInst) = false := by
  have hw : ¬ WellFormed netInst := fun h => h.2.2.2 netInst_net
  exact ⟨netInst_feasible, by simp [graphColoringTwoKTwoNetFreeDec, bitDecode_bitEncode, hw]⟩

/-- The triangle with four colors is colorable, but the number of colors may not exceed the
number of vertices. -/
example : GraphColoring.GraphColoringFeasible (triangle 4) ∧ ¬ WellFormed (triangle 4) :=
  ⟨(Graph (triangle 4)).colorable_of_fintype.mono (by simp), fun h => absurd h.2.1.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphColoringTwoKTwoNetFreeDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [graphColoringTwoKTwoNetFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFree
