/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFreeDefs
import MathlibExt.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph WellFormed
  PartitionIntoCliquesFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoCliquesInstance) :
    partitionIntoCliquesLineGraphTriangleFreeDec (bitEncode i) = true ↔
      LineGraphWellFormed i ∧ PartitionIntoCliquesFeasible i := by
  simp [partitionIntoCliquesLineGraphTriangleFreeDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : PartitionIntoCliquesInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A graph whose distinct vertices are all adjacent is a single clique. -/
private theorem feasible_one (i : PartitionIntoCliquesInstance)
    (h : ∀ u v : Fin i.1, u ≠ v → (Graph i).Adj u v) (hK : 1 ≤ i.2.2) :
    PartitionIntoCliquesFeasible i :=
  ⟨1, hK, fun _ => 0, fun _ x _ y _ hxy => h x y hxy⟩

/-- With at most one clique, two distinct non-adjacent vertices cannot both be covered. -/
private theorem not_feasible_one (i : PartitionIntoCliquesInstance) (hK : i.2.2 ≤ 1)
    (u v : Fin i.1) (huv : u ≠ v) (hn : ¬ (Graph i).Adj u v) :
    ¬ PartitionIntoCliquesFeasible i := by
  rintro ⟨k, hk, c, hc⟩
  have e : c v = c u := Fin.ext (by have := (c u).isLt; have := (c v).isLt; omega)
  exact hn (hc (c u) (show c u = c u from rfl) (show c v = c u from e) huv)

/-- The triangle `0 - 1 - 2 - 0` with bound `K`. -/
private abbrev tri (K : ℕ) : PartitionIntoCliquesInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- Distinct vertices of the triangle are adjacent. -/
private theorem tri_adj (K : ℕ) (u v : Fin 3) (h : u ≠ v) : (Graph (tri K)).Adj u v := by
  rw [graph_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- The path `0 - 1 - 2` with bound `K`. -/
private abbrev p3 (K : ℕ) : PartitionIntoCliquesInstance := (3, [(0, 1), (1, 2)], K)

/-- The ends of the path are not adjacent, so one clique does not cover it. -/
private theorem p3_not_feasible : ¬ PartitionIntoCliquesFeasible (p3 1) :=
  not_feasible_one _ le_rfl 0 2 (by decide) (by rw [graph_adj]; decide)

/-- The claw with centre `0` and leaves `1, 2, 3`, with bound `K`. -/
private abbrev claw (K : ℕ) : PartitionIntoCliquesInstance := (4, [(0, 1), (0, 2), (0, 3)], K)

/-- The claw is covered by the cliques `{0, 1}`, `{2}` and `{3}`. -/
private theorem claw_feasible : PartitionIntoCliquesFeasible (claw 3) := by
  refine ⟨3, le_rfl, fun v => if (v : ℕ) = 0 then 0 else ⟨(v : ℕ) - 1,
      by have h : (v : ℕ) < 4 := v.isLt; omega⟩,
    fun j x hx y hy hxy => ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy
  rw [graph_adj]
  fin_cases x <;> fin_cases y <;> fin_cases j <;> simp_all

/-- The only edge of the complete graph on two vertices is `s(0, 1)`. -/
private theorem top2_edge (e : (⊤ : SimpleGraph (Fin 2)).edgeSet) :
    (e : Sym2 (Fin 2)) = s(0, 1) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

/-- One vertex is the line graph of one edge. -/
private def oneIso :
    Graph ((1, [], 1) : PartitionIntoCliquesInstance) ≃g (⊤ : SimpleGraph (Fin 2)).lineGraph where
  toFun _ := ⟨s(0, 1), by simp⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv e := Subtype.ext (top2_edge e).symm
  map_rel_iff' := by
    intro a b
    simp [Subsingleton.elim a b]

/-- Two disjoint edges `0 - 1` and `2 - 3`. -/
private abbrev matching : SimpleGraph (Fin 4) := Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (2, 3)]

/-- The edges of `matching` are `s(0, 1)` and `s(2, 3)`. -/
private theorem matching_edge (e : matching.edgeSet) :
    (e : Sym2 (Fin 4)) = s(0, 1) ∨ (e : Sym2 (Fin 4)) = s(2, 3) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj] at he
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

/-- Two isolated vertices are the line graph of two disjoint edges. -/
private def twoIso :
    Graph ((2, [], 1) : PartitionIntoCliquesInstance) ≃g matching.lineGraph where
  toFun v := if v = 0 then ⟨s(0, 1), by simp [Cslib.Complexity.Karp.edgeGraph]⟩
    else ⟨s(2, 3), by simp [Cslib.Complexity.Karp.edgeGraph]⟩
  invFun e := if (e : Sym2 (Fin 4)) = s(0, 1) then 0 else 1
  left_inv v := by fin_cases v <;> decide
  right_inv e := by
    rcases matching_edge e with h | h
    · simp only [h, ↓reduceIte]
      exact Subtype.ext h.symm
    · have h' : (e : Sym2 (Fin 4)) ≠ s(0, 1) := by rw [h]; decide
      simp only [h', ↓reduceIte]
      exact Subtype.ext h.symm
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk, SimpleGraph.lineGraph_adj_iff_exists, Graph,
      Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.not_mem_nil, or_self,
      and_false, iff_false]
    fin_cases a <;> fin_cases b <;> simp [Sym2.mem_iff]

/-- The claw is not a line graph. In `L(H)` the centre would be an edge `e` of `H`, and each of
the three leaves an edge sharing an endpoint with `e`; two of them share the same endpoint, so
they are adjacent in `L(H)`, while distinct leaves of the claw are not adjacent. -/
private theorem claw_not_isLineGraph :
    ¬ MetaMathlibExt.SimpleGraph.IsLineGraph (Graph (claw 3)) := by
  have claw_adj : ∀ u v : Fin 4, (Graph (claw 3)).Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) := by
    intro u v
    rw [graph_adj]
    fin_cases u <;> fin_cases v <;> decide
  rintro ⟨k, H, ⟨e⟩⟩
  have meet : ∀ i : Fin 4, i ≠ 0 →
      ∃ v, v ∈ (e 0 : Sym2 (Fin k)) ∧ v ∈ (e i : Sym2 (Fin k)) := by
    intro i hi
    have h : (Graph (claw 3)).Adj 0 i := (claw_adj 0 i).2 ⟨hi.symm, Or.inl rfl⟩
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


/-- Two isolated vertices cannot be one clique. -/
private theorem two_not_feasible : ¬ PartitionIntoCliquesFeasible ((2, [],
    1) : PartitionIntoCliquesInstance) :=
  not_feasible_one _ le_rfl 0 1 (by decide) (by rw [graph_adj]; decide)

/-- Two disjoint edges are triangle-free: they are 2-colorable by parity. -/
private theorem matching_cliqueFree : matching.CliqueFree 3 := by
  have h : matching.Colorable 2 :=
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨(v : ℕ) % 2, Nat.mod_lt _ two_pos⟩) fun {u v} huv e => by
      have e' : (u : ℕ) % 2 = (v : ℕ) % 2 := congrArg Fin.val e
      simp only [matching, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at huv
      fin_cases u <;> fin_cases v <;> simp_all⟩
  exact h.cliqueFree (by decide)

/-- One vertex is the line graph of one edge, which is triangle-free: accepted with bound
`1`. -/
example : partitionIntoCliquesLineGraphTriangleFreeDec
    (bitEncode ((1, [], 1) : PartitionIntoCliquesInstance)) = true := by
  have hw : LineGraphWellFormed ((1, [], 1) : PartitionIntoCliquesInstance) :=
    ⟨by unfold PartitionIntoCliques.WellFormed; decide, 2, ⊤,
      SimpleGraph.cliqueFree_of_card_lt (by simp), ⟨oneIso⟩⟩
  have hf : PartitionIntoCliquesFeasible ((1, [], 1) : PartitionIntoCliquesInstance) :=
    feasible_one _ (fun u v h => absurd (Subsingleton.elim u v) h) le_rfl
  simp [partitionIntoCliquesLineGraphTriangleFreeDec, bitDecode_bitEncode, hw, hf]

/-- Two isolated vertices are the line graph of two disjoint edges, a triangle-free graph, but
they are not one clique: the well-formed bound `1` is rejected. -/
example : LineGraphWellFormed ((2, [], 1) : PartitionIntoCliquesInstance) ∧
    partitionIntoCliquesLineGraphTriangleFreeDec
      (bitEncode ((2, [], 1) : PartitionIntoCliquesInstance)) = false :=
  ⟨⟨by unfold PartitionIntoCliques.WellFormed; decide, 4, matching, matching_cliqueFree,
      ⟨twoIso⟩⟩,
    by simp [partitionIntoCliquesLineGraphTriangleFreeDec, bitDecode_bitEncode, two_not_feasible]⟩

/-- The claw is covered by three cliques, but it is not a line graph at all: rejected. -/
example : PartitionIntoCliquesFeasible (claw 3) ∧
    partitionIntoCliquesLineGraphTriangleFreeDec (bitEncode (claw 3)) = false := by
  have h : ¬ LineGraphWellFormed (claw 3) := fun ⟨_, k, H, _, e⟩ => claw_not_isLineGraph ⟨k, H, e⟩
  exact ⟨claw_feasible,
    by simp [partitionIntoCliquesLineGraphTriangleFreeDec, bitDecode_bitEncode, h]⟩

/-- The bound may not exceed the number of vertices. -/
example : ¬ LineGraphWellFormed (tri 4) := fun h => absurd h.1.2.2 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoCliquesLineGraphTriangleFreeDec [true] = false := by
  have h : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [partitionIntoCliquesLineGraphTriangleFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFree
