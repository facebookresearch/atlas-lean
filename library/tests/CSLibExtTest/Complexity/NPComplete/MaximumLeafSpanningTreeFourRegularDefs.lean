/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegularDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegular

open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree
  (MaximumLeafSpanningTreeInstance MaximumLeafSpanningTreeFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MaximumLeafSpanningTreeInstance) :
    maximumLeafSpanningTreeFourRegularDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumLeafSpanningTreeFeasible i := by
  simp [maximumLeafSpanningTreeFourRegularDec, bitDecode_bitEncode]

/-- The degree of a vertex of an edge-list graph counts the other vertices it is listed with. -/
private theorem degree_edgeGraph (n : ℕ) (es : List (ℕ × ℕ)) (v : Fin n)
    [Fintype ((Cslib.Complexity.Karp.edgeGraph n es).neighborSet v)] :
    (Cslib.Complexity.Karp.edgeGraph n es).degree v = (Finset.univ.filter fun w : Fin n =>
      v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ es ∨ ((w : ℕ), (v : ℕ)) ∈ es)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- The edges of the complete graph on five vertices, those at `0` first. -/
private abbrev k5 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- The star at `0`, a spanning tree of the complete graph on five vertices. -/
private abbrev star : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4)]

open Classical in
/-- The complete graph on five vertices is regular of degree four. -/
private theorem k5_regular : (Cslib.Complexity.Karp.edgeGraph 5 k5).IsRegularOfDegree 4 := by
  intro v
  rw [degree_edgeGraph]
  revert v
  decide

/-- The star at `0` is connected. -/
private theorem star_connected : (Cslib.Complexity.Karp.edgeGraph 5 star).Connected := by
  have r0 : ∀ w : Fin 5, (Cslib.Complexity.Karp.edgeGraph 5 star).Reachable 0 w := by
    intro w
    fin_cases w
    · rfl
    all_goals exact SimpleGraph.Adj.reachable (by simp [Cslib.Complexity.Karp.edgeGraph])
  exact ⟨fun u v => (r0 u).symm.trans (r0 v)⟩

/-- Each of `1, 2, 3, 4` is an endpoint of exactly one edge of the star. -/
private theorem star_leaves : ∀ v ∈ ({1, 2, 3, 4} : Finset (Fin 5)),
    ∃! e ∈ star, e.1 = (v : ℕ) ∨ e.2 = (v : ℕ) := by
  intro v hv
  have hv0 : (v : ℕ) ≠ 0 := by fin_cases v <;> simp_all
  refine ⟨(0, v), ⟨?_, Or.inr rfl⟩, ?_⟩
  · fin_cases v <;> simp_all
  · rintro e ⟨he, hev⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp only [Prod.mk.injEq, true_and] at hev ⊢ <;>
      omega

/-- The complete graph on five vertices, asking for four leaves. -/
private abbrev yes : MaximumLeafSpanningTreeInstance := (5, k5, 4)

/-- The complete graph on five vertices is a well-formed instance. -/
private theorem yes_wellFormed : WellFormed yes :=
  ⟨by unfold MaximumLeafSpanningTree.WellFormed; decide, k5_regular, by decide, by decide⟩

/-- The star at `0` is a spanning tree with the four leaves `1, 2, 3, 4`. -/
private theorem yes_feasible : MaximumLeafSpanningTreeFeasible yes :=
  ⟨star, by decide, by decide, rfl, star_connected, {1, 2, 3, 4}, by decide, star_leaves⟩

/-- The complete graph on five vertices is accepted. -/
example : maximumLeafSpanningTreeFourRegularDec (bitEncode yes) = true := by
  simp [maximumLeafSpanningTreeFourRegularDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- Two disjoint copies of the complete graph on five vertices. -/
private abbrev twoK5 : List (ℕ × ℕ) :=
  k5 ++ k5.map fun e => (e.1 + 5, e.2 + 5)

/-- Two disjoint complete graphs on five vertices, asking for one leaf. -/
private abbrev split : MaximumLeafSpanningTreeInstance := (10, twoK5, 1)

/-- Two disjoint complete graphs on five vertices form a well-formed instance. -/
private theorem split_wellFormed : WellFormed split := by
  refine ⟨by unfold MaximumLeafSpanningTree.WellFormed; decide, fun v => ?_, by decide, by decide⟩
  rw [degree_edgeGraph]
  revert v
  decide

/-- A disconnected graph has no spanning tree: no tree edge joins the two halves. -/
private theorem split_not_feasible : ¬ MaximumLeafSpanningTreeFeasible split := by
  rintro ⟨T, hs, -, -, hconn, -⟩
  have hside : ∀ e ∈ twoK5, (e.1 < 5 ↔ e.2 < 5) := by decide
  have hstay : ∀ {u w : Fin 10}, (Cslib.Complexity.Karp.edgeGraph 10 T).Reachable u w →
      ((u : ℕ) < 5 ↔ (w : ℕ) < 5) := by
    rintro u w ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih =>
      rw [← ih]
      simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
      rcases h.2 with h' | h'
      · simpa using hside _ (hs.subset h')
      · simpa using (hside _ (hs.subset h')).symm
  have h := hstay (hconn.preconnected 0 5)
  simp at h

/-- The disconnected instance is rejected although it is well formed. -/
example : maximumLeafSpanningTreeFourRegularDec (bitEncode split) = false := by
  simp [maximumLeafSpanningTreeFourRegularDec, bitDecode_bitEncode, split_not_feasible]

/-- The single edge `0 - 1` is a spanning tree of itself, with one leaf asked for. -/
private theorem edge_feasible : MaximumLeafSpanningTreeFeasible (2, [(0, 1)], 1) := by
  have hadj : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).Adj 0 1 := by
    simp [Cslib.Complexity.Karp.edgeGraph]
  refine ⟨[(0, 1)], List.Sublist.refl _, by simp, rfl, ⟨fun u v => ?_⟩, {0}, le_rfl, ?_⟩
  · fin_cases u <;> fin_cases v
    · rfl
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · rfl
  · intro v hv
    rw [Finset.mem_singleton.mp hv]
    exact ⟨(0, 1), ⟨by simp, Or.inl rfl⟩, fun e he => List.mem_singleton.mp he.1⟩

/-- A single edge is not regular of degree four, so the instance is malformed. -/
private theorem edge_not_wellFormed : ¬ WellFormed (2, [(0, 1)], 1) := by
  rintro ⟨-, hreg, -⟩
  have h := hreg 0
  rw [degree_edgeGraph] at h
  revert h
  decide

/-- Well-formedness matters: the feasible single edge is rejected. -/
example : maximumLeafSpanningTreeFourRegularDec (bitEncode (2, [(0, 1)], 1)) = false := by
  simp [maximumLeafSpanningTreeFourRegularDec, bitDecode_bitEncode, edge_not_wellFormed]

/-- Malformed: the bound on the leaves is zero. -/
example : ¬ WellFormed (5, k5, 0) := by
  rintro ⟨-, -, h, -⟩
  exact absurd h (by decide)

/-- Malformed: the bound on the leaves exceeds the vertex count. -/
example : ¬ WellFormed (5, k5, 6) := by
  rintro ⟨-, -, -, h⟩
  exact absurd h (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumLeafSpanningTreeFourRegularDec [true] = false := by
  have h : bitDecode (α := MaximumLeafSpanningTreeInstance) [true] = none := rfl
  simp [maximumLeafSpanningTreeFourRegularDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegular
