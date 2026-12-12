/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FourColorabilityP7FreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.FourColorabilityP7Free

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    fourColorabilityP7FreeDec (bitEncode i) = true ↔ WellFormed i ∧
        GraphColoring.GraphColoringFeasible i := by
  simp [fourColorabilityP7FreeDec, bitDecode_bitEncode]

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

/-- The complete graph on 5 vertices with `K` colors. -/
private abbrev big (K : ℕ) : GraphColoringInstance := (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2),
    (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)], K)

/-- The graph of `big 0` is complete. -/
private theorem big_graph_zero : Graph (big 0) = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The graph of `big K` does not depend on `K`. -/
private theorem big_graph (K : ℕ) : Graph (big K) = ⊤ := big_graph_zero

/-- The path on 7 vertices with `K` colors. -/
private abbrev path (K : ℕ) : GraphColoringInstance := (7, [(0, 1), (1, 2), (2, 3), (3, 4), (4,
    5), (5, 6)], K)

/-- The graph of `path 0` is the path graph. -/
private theorem path_graph_zero : Graph (path 0) = SimpleGraph.pathGraph 7 := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.pathGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The graph of `path K` does not depend on `K`. -/
private theorem path_graph (K : ℕ) : Graph (path K) = SimpleGraph.pathGraph 7 :=
  path_graph_zero

/-- The triangle has too few vertices for an induced `P_7` and is 4-colorable: the decision
problem accepts it. -/
example : fourColorabilityP7FreeDec (bitEncode (triangle 4)) = true := by
  have hw : WellFormed (triangle 4) :=
    ⟨by unfold GraphColoring.WellFormed; decide, rfl, not_indContained_of_card (by decide) _ _⟩
  have hf : GraphColoring.GraphColoringFeasible (triangle 4) :=
    (Graph (triangle 4)).colorable_of_fintype.mono (by simp)
  simp [fourColorabilityP7FreeDec, bitDecode_bitEncode, hw, hf]

/-- The complete graph on 5 vertices has no induced `P_7` (any two path vertices at distance two
would have to be adjacent), and 4 colors do not suffice: the decision problem rejects it. -/
example : WellFormed (big 4) ∧ fourColorabilityP7FreeDec (bitEncode (big 4)) = false := by
  have hw : WellFormed (big 4) := by
    refine ⟨by unfold GraphColoring.WellFormed; decide, rfl, ?_⟩
    rw [big_graph]
    exact not_indContained_top _ (x := 0) (y := 2) (by decide)
      (by rw [SimpleGraph.pathGraph_adj]; decide)
  have hf : ¬ GraphColoring.GraphColoringFeasible (big 4) := by
    unfold GraphColoring.GraphColoringFeasible
    rw [big_graph]
    exact top_not_colorable 4
  exact ⟨hw, by simp [fourColorabilityP7FreeDec, bitDecode_bitEncode, hf]⟩

/-- The path on 7 vertices is 4-colorable (it is bipartite), but it is an induced `P_7` of
itself: the decision problem rejects it. -/
example : GraphColoring.WellFormed (path 4) ∧ GraphColoring.GraphColoringFeasible (path 4) ∧
    fourColorabilityP7FreeDec (bitEncode (path 4)) = false := by
  have hw : ¬ WellFormed (path 4) := fun h => h.2.2 (by rw [path_graph])
  refine ⟨by unfold GraphColoring.WellFormed; decide,
    SimpleGraph.Colorable.mono (by decide : 2 ≤ 4) ⟨SimpleGraph.Coloring.mk
      (fun v => (⟨v.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2)) fun {u v} h => ?_⟩,
    by simp [fourColorabilityP7FreeDec, bitDecode_bitEncode, hw]⟩
  rw [path_graph, SimpleGraph.pathGraph_adj] at h
  intro e
  simp only [Fin.mk.injEq] at e
  omega

/-- The triangle is 3-colorable and has no induced `P_7`, but the number of colors must be
`4`. -/
example : GraphColoring.GraphColoringFeasible (triangle 3) ∧ ¬ WellFormed (triangle 3) :=
  ⟨(Graph (triangle 3)).colorable_of_fintype.mono (by simp), fun h => absurd h.2.1 (by decide)⟩

/-- A self-loop is malformed for the underlying GRAPH K-COLORABILITY instance. -/
example : ¬ WellFormed ((2, [(0, 0)], 4) : GraphColoringInstance) := fun h =>
  absurd h.1 (by unfold GraphColoring.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : fourColorabilityP7FreeDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [fourColorabilityP7FreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.FourColorabilityP7Free
