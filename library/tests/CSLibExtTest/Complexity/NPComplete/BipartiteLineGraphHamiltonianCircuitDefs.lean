/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianCircuitDefs
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianCircuit

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open SimpleGraph

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianCycleUndirectedInstance) :
    bipartiteLineGraphHamiltonianCircuitDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [bipartiteLineGraphHamiltonianCircuitDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The claw: center `0` joined to the leaves `1, 2, 3`. -/
private abbrev claw : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (0, 2), (0, 3)])

/-- The triangle's graph is complete. -/
private theorem triangle_graph : Graph triangle = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The star with center `0` and three leaves is bipartite: color the center `0`, the leaves
`1`. -/
private theorem star_isBipartite : (starGraph (0 : Fin 4)).IsBipartite :=
  ⟨Coloring.mk (fun v => if v = 0 then 0 else 1) fun {u v} h => by
    rw [starGraph_adj] at h
    rcases h with ⟨hne, rfl | rfl⟩ <;> simp_all [eq_comm]⟩

/-- The edge `{0, j + 1}` of the star. -/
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

/-- The triangle is the line graph of the star `K_{1,3}`: any two star edges share the
center. -/
private theorem triangle_isBipartiteLineGraph : IsBipartiteLineGraph (Graph triangle) := by
  refine ⟨4, starGraph 0, star_isBipartite, ⟨⟨Equiv.ofBijective _ starEdge_bijective, ?_⟩⟩⟩
  intro a b
  rw [triangle_graph, top_adj, lineGraph_adj_iff_exists]
  simp only [Equiv.ofBijective_apply]
  refine ⟨fun h => fun hab => h.1 (congrArg _ hab), fun hab => ⟨?_, 0, ?_, ?_⟩⟩
  · exact fun h => hab (starEdge_bijective.1 h)
  · simp [starEdge]
  · simp [starEdge]

/-- The triangle is well formed: a simple graph, the line graph of a bipartite graph. -/
private theorem triangle_wellFormed : WellFormed triangle :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, triangle_isBipartiteLineGraph⟩

/-- The cycle `0, 1, 2, 0` is Hamiltonian. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle := by
  refine ⟨le_rfl, fun _ => ⟨0, .cons (v := 1) ?_ (.cons (v := 2) ?_ (.cons ?_ .nil)), ?_⟩⟩
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  · refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, ?_⟩
    · simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]
    · simp

/-- The decision problem accepts the triangle. -/
example : bipartiteLineGraphHamiltonianCircuitDec (bitEncode triangle) = true := by
  simp [bipartiteLineGraphHamiltonianCircuitDec, bitDecode_bitEncode, triangle_wellFormed,
    triangle_feasible]

/-- An element of `s(a, b)` is `a` or `b`, so three elements of it include a repeat. -/
private theorem three_mem {α : Type*} (z : Sym2 α) {x y w : α} (hx : x ∈ z) (hy : y ∈ z)
    (hw : w ∈ z) : x = y ∨ x = w ∨ y = w := by
  induction z using Sym2.ind with
  | mk a b =>
    rw [Sym2.mem_iff] at hx hy hw
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hw with rfl | rfl <;> simp

/-- The claw is not a line graph at all: the three leaf edges would each meet the center edge,
two of them at the same end, and those two would be adjacent. -/
example : ¬ IsBipartiteLineGraph (Graph claw) := by
  rintro ⟨k, H, -, ⟨e⟩⟩
  have adj : ∀ j : Fin 4, j ≠ 0 → (Graph claw).Adj 0 j := by
    intro j hj
    fin_cases j <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  have nadj : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → ¬ (Graph claw).Adj i j := by
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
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

/-- The one-vertex graph is the line graph of a single edge. -/
private theorem one_isBipartiteLineGraph : IsBipartiteLineGraph (Graph (1, [])) := by
  have hb : Function.Bijective fun _ : Fin 1 =>
      (⟨s(0, 1), by simp⟩ : (⊤ : SimpleGraph (Fin 2)).edgeSet) := by
    refine ⟨fun a b _ => Subsingleton.elim a b, fun ⟨e, he⟩ => ⟨0, Subtype.ext ?_⟩⟩
    induction e using Sym2.ind with
    | mk x y =>
      rw [mem_edgeSet, top_adj] at he
      fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]
  refine ⟨2, ⊤, (⊤ : SimpleGraph (Fin 2)).colorable_of_fintype.mono (by simp),
    ⟨⟨Equiv.ofBijective _ hb, fun {a b} => ?_⟩⟩⟩
  rw [lineGraph_adj_iff_exists, Subsingleton.elim a b]
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- It rejects the one-vertex graph, a well-formed bipartite line graph, by the bound
`3 ≤ n`. -/
example : WellFormed (1, []) ∧ bipartiteLineGraphHamiltonianCircuitDec
    (bitEncode ((1, []) : HamiltonianCycleUndirectedInstance)) = false := by
  have hw : WellFormed (1, []) :=
    ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, one_isBipartiteLineGraph⟩
  have hf : ¬ HamiltonianCycleUndirectedFeasible (1, []) := fun h => absurd h.1 (by decide)
  exact ⟨hw, by simp [bipartiteLineGraphHamiltonianCircuitDec, bitDecode_bitEncode, hf]⟩

/-- Malformed but feasible: the triangle with an edge listed twice has the same Hamiltonian
graph, and the decision problem rejects it only through `WellFormed`. -/
example : HamiltonianCycleUndirectedFeasible (3, [(0, 1), (0, 1), (1, 2), (2, 0)]) ∧
    bipartiteLineGraphHamiltonianCircuitDec
      (bitEncode ((3, [(0, 1), (0, 1), (1, 2), (2, 0)]) : HamiltonianCycleUndirectedInstance)) =
        false := by
  have hw : ¬ WellFormed (3, [(0, 1), (0, 1), (1, 2), (2, 0)]) :=
    fun h => absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)
  have hg : Graph (3, [(0, 1), (0, 1), (1, 2), (2, 0)]) = Graph triangle := by
    ext u v
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  obtain ⟨h3, hH⟩ := triangle_feasible
  exact ⟨⟨h3, hg ▸ hH⟩,
    by simp [bipartiteLineGraphHamiltonianCircuitDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : bipartiteLineGraphHamiltonianCircuitDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [bipartiteLineGraphHamiltonianCircuitDec, h]

end MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianCircuit
