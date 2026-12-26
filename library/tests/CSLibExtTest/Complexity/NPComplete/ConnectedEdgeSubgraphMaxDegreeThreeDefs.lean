/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThreeDefs
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThree

open EdgeSubgraph (EdgeSubgraphInstance)
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open _root_.SimpleGraph

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EdgeSubgraphInstance) :
    connectedEdgeSubgraphMaxDegreeThreeDec (bitEncode i) = true ↔
      WellFormed i ∧ ConnectedEdgeSubgraphFeasible i := by
  simp [connectedEdgeSubgraphMaxDegreeThreeDec, bitDecode_bitEncode]

/-- The triangle's edges. -/
private abbrev triangleEdges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 0)]

/-- The claw's edges: center `0`, leaves `1, 2, 3`. -/
private abbrev clawEdges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3)]

/-- The triangle's graph is complete. -/
private theorem triangle_graph : edgeGraph 3 triangleEdges = ⊤ := by
  ext u v
  simp only [edgeGraph, fromRel_adj, top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The edge `{0, j + 1}` of the star with three leaves. -/
private def starEdge (j : Fin 3) : (starGraph (0 : Fin 4)).edgeSet :=
  ⟨s(0, j.succ), by simp [starGraph_adj, Fin.succ_ne_zero, eq_comm]⟩

/-- The three star edges are the whole edge set, each once. -/
private theorem starEdge_bijective : Function.Bijective starEdge := by
  refine ⟨fun a b h => ?_, fun ⟨e, he⟩ => ?_⟩
  · have := congrArg Subtype.val h
    simp only [starEdge, Sym2.eq_iff] at this
    rcases this with ⟨-, h⟩ | ⟨h, -⟩
    · exact Fin.succ_injective _ h
    · exact absurd h.symm (Fin.succ_ne_zero _)
  · induction e using Sym2.ind with
    | mk x y =>
      rw [mem_edgeSet, starGraph_adj] at he
      rcases he with ⟨hne, rfl | rfl⟩
      · exact ⟨y.pred hne.symm, Subtype.ext (by simp [starEdge])⟩
      · exact ⟨x.pred hne, Subtype.ext (by simp [starEdge, Sym2.eq_swap])⟩

/-- The triangle is a line graph: that of the star with three leaves. -/
private theorem triangle_isLineGraph : MetaMathlibExt.SimpleGraph.IsLineGraph
    (edgeGraph 3 triangleEdges) := by
  refine ⟨4, starGraph 0, ⟨⟨Equiv.ofBijective _ starEdge_bijective, ?_⟩⟩⟩
  intro a b
  rw [triangle_graph, top_adj, lineGraph_adj_iff_exists]
  simp only [Equiv.ofBijective_apply]
  refine ⟨fun h => fun hab => h.1 (congrArg _ hab), fun hab => ⟨?_, 0, ?_, ?_⟩⟩
  · exact fun h => hab (starEdge_bijective.1 h)
  · simp [starEdge]
  · simp [starEdge]

/-- The triangle with bound `3` is well formed: a simple graph of degree at most `3`. -/
private theorem triangle_wellFormed : WellFormed (3, triangleEdges, 3) :=
  ⟨by unfold EdgeSubgraph.WellFormed; decide, fun v => by
    classical
    have h := (EdgeSubgraph.Graph (3, triangleEdges, 3)).degree_lt_card_verts v
    simp only [Fintype.card_fin] at h
    exact le_of_lt (by convert h using 1)⟩

/-- All three triangle edges form a connected line graph. -/
private theorem triangle_feasible : ConnectedEdgeSubgraphFeasible (3, triangleEdges, 3) :=
  ⟨triangleEdges, List.Sublist.refl _, le_rfl, triangle_graph ▸ connected_top,
    triangle_isLineGraph⟩

/-- The decision problem accepts the triangle with bound `3`. -/
example : connectedEdgeSubgraphMaxDegreeThreeDec
    (bitEncode ((3, triangleEdges, 3) : EdgeSubgraphInstance)) = true := by
  simp [connectedEdgeSubgraphMaxDegreeThreeDec, bitDecode_bitEncode, triangle_wellFormed,
    triangle_feasible]

/-- An element of `s(a, b)` is `a` or `b`, so three elements of it include a repeat. -/
private theorem three_mem {α : Type*} (z : Sym2 α) {x y w : α} (hx : x ∈ z) (hy : y ∈ z)
    (hw : w ∈ z) : x = y ∨ x = w ∨ y = w := by
  induction z using Sym2.ind with
  | mk a b =>
    rw [Sym2.mem_iff] at hx hy hw
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hw with rfl | rfl <;> simp

/-- The claw is not a line graph: its three leaf edges would each meet the center edge, two at
the same end. -/
private theorem claw_not_lineGraph :
    ¬ MetaMathlibExt.SimpleGraph.IsLineGraph (edgeGraph 4 clawEdges) := by
  rintro ⟨k, H, ⟨e⟩⟩
  have adj : ∀ j : Fin 4, j ≠ 0 → (edgeGraph 4 clawEdges).Adj 0 j := by
    intro j hj
    fin_cases j <;> simp_all [edgeGraph]
  have nadj : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → ¬ (edgeGraph 4 clawEdges).Adj i j := by
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all [edgeGraph]
  have meet : ∀ j : Fin 4, j ≠ 0 →
      ∃ v, v ∈ ((e 0 : H.edgeSet) : Sym2 (Fin k)) ∧ v ∈ ((e j : H.edgeSet) : Sym2 (Fin k)) :=
    fun j hj => (lineGraph_adj_iff_exists.mp (e.map_adj_iff.mpr (adj j hj))).2
  have apart : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ v,
      v ∈ ((e i : H.edgeSet) : Sym2 (Fin k)) → v ∉ ((e j : H.edgeSet) : Sym2 (Fin k)) := by
    intro i j hi hj hij v hvi hvj
    exact nadj i j hi hj (e.map_adj_iff.mp (lineGraph_adj_iff_exists.mpr
      ⟨fun h => hij (e.injective h), v, hvi, hvj⟩))
  obtain ⟨v1, h01, h1⟩ := meet 1 (by decide)
  obtain ⟨v2, h02, h2⟩ := meet 2 (by decide)
  obtain ⟨v3, h03, h3⟩ := meet 3 (by decide)
  rcases three_mem _ h01 h02 h03 with rfl | rfl | rfl
  · exact apart 1 2 (by decide) (by decide) (by decide) _ h1 h2
  · exact apart 1 3 (by decide) (by decide) (by decide) _ h1 h3
  · exact apart 2 3 (by decide) (by decide) (by decide) _ h2 h3

/-- It rejects the claw with bound `3`, a well-formed instance of degree `3`: the bound forces
all three edges, and the claw is no line graph. -/
example : WellFormed (4, clawEdges, 3) ∧ connectedEdgeSubgraphMaxDegreeThreeDec
    (bitEncode ((4, clawEdges, 3) : EdgeSubgraphInstance)) = false := by
  have hw : WellFormed (4, clawEdges, 3) :=
    ⟨by unfold EdgeSubgraph.WellFormed; decide, fun v => by
      classical
      have h := (EdgeSubgraph.Graph (4, clawEdges, 3)).degree_lt_card_verts v
      simp only [Fintype.card_fin] at h
      exact Nat.lt_succ_iff.mp (by convert h using 1)⟩
  have hf : ¬ ConnectedEdgeSubgraphFeasible (4, clawEdges, 3) := by
    rintro ⟨es, hsub, hlen, -, hline⟩
    have := hsub.eq_of_length (le_antisymm hsub.length_le hlen)
    subst this
    exact claw_not_lineGraph hline
  exact ⟨hw, by simp [connectedEdgeSubgraphMaxDegreeThreeDec, bitDecode_bitEncode, hf]⟩

/-- A walk that starts at the isolated vertex `2` of the edge `0 — 1` never leaves it. -/
private theorem isolated_walk {u v : Fin 3} (p : (edgeGraph 3 [(0, 1)]).Walk u v) :
    u = 2 → v = 2 := by
  induction p with
  | nil => exact id
  | cons h _ ih =>
    rintro rfl
    revert h
    simp [edgeGraph]

/-- The chosen edges must connect every vertex, not just their own ends: the edge `0 — 1` on
three vertices leaves `2` isolated. -/
example : ¬ ConnectedEdgeSubgraphFeasible (3, [(0, 1)], 1) := by
  rintro ⟨es, hsub, hlen, hconn, -⟩
  have : es = [(0, 1)] := hsub.eq_of_length (le_antisymm hsub.length_le hlen)
  subst this
  obtain ⟨p⟩ := hconn.preconnected 2 0
  exact absurd (isolated_walk p rfl) (by decide)

/-- Malformed but feasible: the bound `0` is not positive, though the triangle meets it; the
decision problem rejects the instance only through `WellFormed`. -/
example : ConnectedEdgeSubgraphFeasible (3, triangleEdges, 0) ∧
    connectedEdgeSubgraphMaxDegreeThreeDec
      (bitEncode ((3, triangleEdges, 0) : EdgeSubgraphInstance)) = false := by
  have hw : ¬ WellFormed (3, triangleEdges, 0) := fun h => absurd h.1.2.1 (by decide)
  exact ⟨⟨triangleEdges, List.Sublist.refl _, Nat.zero_le _, triangle_graph ▸ connected_top,
    triangle_isLineGraph⟩,
    by simp [connectedEdgeSubgraphMaxDegreeThreeDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the center of the star with four leaves has degree `4`. -/
example : ¬ WellFormed (5, [(0, 1), (0, 2), (0, 3), (0, 4)], 1) := by
  classical
  rintro ⟨-, h⟩
  have h0 := h 0
  let G := EdgeSubgraph.Graph (5, [(0, 1), (0, 2), (0, 3), (0, 4)], 1)
  have hinj : Function.Injective fun j : Fin 4 =>
      (⟨j.succ, by fin_cases j <;> simp [G, EdgeSubgraph.Graph, edgeGraph]⟩ :
        G.neighborSet 0) :=
    fun a b hab => Fin.succ_injective _ (congrArg Subtype.val hab)
  have h4 : 4 ≤ G.degree 0 := by
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at this
    rw [← _root_.SimpleGraph.card_neighborSet_eq_degree]
    convert this using 2
  have : G.degree 0 ≤ 3 := by convert h0
  omega

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : connectedEdgeSubgraphMaxDegreeThreeDec [true] = false := by
  have h : bitDecode (α := EdgeSubgraphInstance) [true] = none := rfl
  simp [connectedEdgeSubgraphMaxDegreeThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThree
