/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartiteDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MultipleChoiceMatching (MultipleChoiceMatchingInstance Graph
  MultipleChoiceMatchingFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MultipleChoiceMatchingInstance) :
    multipleChoiceMatchingBipartiteDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipleChoiceMatchingFeasible i := by
  simp [multipleChoiceMatchingBipartiteDec, bitDecode_bitEncode]

/-- One edge `0 - 1` in class `0`; bound `1`. -/
private abbrev oneEdge (n : ℕ) : MultipleChoiceMatchingInstance := (n, [(0, 1, 0)], 1)

/-- Two disjoint edges `0 - 1` and `2 - 3`, in classes `c₀` and `c₁`; bound `2`. -/
private abbrev twoEdges (c₀ c₁ : ℕ) : MultipleChoiceMatchingInstance :=
  (4, [(0, 1, c₀), (2, 3, c₁)], 2)

/-- In `twoEdges`, two vertices are adjacent exactly when they are distinct and in the same
pair. -/
private theorem twoEdges_adj (c₀ c₁ : ℕ) (a b : Fin 4) :
    (Graph (twoEdges c₀ c₁)).Adj a b ↔ a ≠ b ∧ (a : ℕ) / 2 = (b : ℕ) / 2 := by
  fin_cases a <;> fin_cases b <;>
    simp [Graph, MultipleChoiceMatching.edgeList, Cslib.Complexity.Karp.edgeGraph]

/-- The two vertices of `oneEdge 2` are adjacent. -/
private theorem oneEdge_adj : (Graph (oneEdge 2)).Adj 0 1 := by
  simp [Graph, MultipleChoiceMatching.edgeList, Cslib.Complexity.Karp.edgeGraph]

/-- The single edge `0 - 1` is a matching of the whole graph `oneEdge 2`. -/
private theorem oneEdge_feasible : MultipleChoiceMatchingFeasible (oneEdge 2) := by
  refine ⟨⊤, fun v _ => ⟨⟨1 - v, by have := v.isLt; show _ < 2; omega⟩, ?_, fun w hw => ?_⟩, ?_, ?_⟩
  · dsimp only
    rw [SimpleGraph.Subgraph.top_adj]
    fin_cases v
    · exact oneEdge_adj
    · exact oneEdge_adj.symm
  · dsimp only at hw
    rw [SimpleGraph.Subgraph.top_adj] at hw
    have hne := hw.ne
    fin_cases v <;> fin_cases w <;> simp_all
  · rw [SimpleGraph.Subgraph.edgeSet_top]
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨s(0, 1), oneEdge_adj⟩
  · intro e he e' he' _ _ _
    simp only [List.mem_singleton] at he he'
    rw [he, he']

/-- The whole graph `twoEdges` is a matching: every vertex has exactly one neighbor. -/
private theorem top_isMatching (c₀ c₁ : ℕ) :
    (⊤ : (Graph (twoEdges c₀ c₁)).Subgraph).IsMatching := by
  intro v _
  have hv : (v : ℕ) < 4 := v.isLt
  refine ⟨⟨if (v : ℕ) % 2 = 0 then v + 1 else v - 1, by show _ < 4; split <;> omega⟩, ?_,
    fun w hw => ?_⟩
  · dsimp only
    rw [SimpleGraph.Subgraph.top_adj, twoEdges_adj, ne_eq, Fin.ext_iff]
    split <;> simp <;> omega
  · dsimp only at hw
    rw [SimpleGraph.Subgraph.top_adj, twoEdges_adj, ne_eq, Fin.ext_iff] at hw
    have : (w : ℕ) < 4 := w.isLt
    rw [Fin.ext_iff]
    split <;> simp <;> omega

/-- The edges of `twoEdges` are `{0, 1}` and `{2, 3}`. -/
private theorem edgeSet_eq (c₀ c₁ : ℕ) :
    (Graph (twoEdges c₀ c₁)).edgeSet = {s(0, 1), s(2, 3)} := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, twoEdges_adj]
    fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]

/-- With the two edges in different classes, both together form a valid matching. -/
private theorem twoEdges_distinct_feasible : MultipleChoiceMatchingFeasible (twoEdges 0 1) := by
  refine ⟨⊤, top_isMatching 0 1, ?_, ?_⟩
  · rw [SimpleGraph.Subgraph.edgeSet_top, edgeSet_eq, Set.ncard_pair (by decide)]
  · intro e he e' he' hc _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> simp_all

/-- With both edges in class `0`, a matching of two edges needs both, which share a class. -/
private theorem twoEdges_same_infeasible : ¬ MultipleChoiceMatchingFeasible (twoEdges 0 0) := by
  rintro ⟨M, -, hcard, hcls⟩
  have hsub : M.edgeSet ⊆ {s(0, 1), s(2, 3)} := (edgeSet_eq 0 0) ▸ M.edgeSet_subset
  have forced : ∀ e ∈ ({s(0, 1), s(2, 3)} : Set (Sym2 (Fin 4))), e ∈ M.edgeSet := by
    intro e he
    by_contra hn
    have hsub' : M.edgeSet ⊆ ({s(0, 1), s(2, 3)} : Set (Sym2 (Fin 4))) \ {e} :=
      fun x hx => ⟨hsub hx, fun h => hn (by rw [Set.mem_singleton_iff] at h; exact h ▸ hx)⟩
    have := Set.ncard_le_ncard hsub' (Set.toFinite _)
    rw [Set.ncard_sdiff_singleton_of_mem he, Set.ncard_pair (by decide)] at this
    have : 2 ≤ M.edgeSet.ncard := hcard
    omega
  have h01 : M.Adj 0 1 := forced s(0, 1) (by simp)
  have h23 : M.Adj 2 3 := forced s(2, 3) (by simp)
  exact absurd (hcls (0, 1, 0) (by simp) (2, 3, 0) (by simp) rfl
    ⟨by decide, by decide, h01⟩ ⟨by decide, by decide, h23⟩) (by decide)

/-- `oneEdge 2` satisfies the restriction: bipartite, one edge per class, `2 · 1 = 2`. -/
private theorem oneEdge_wellFormed : WellFormed (oneEdge 2) :=
  ⟨by unfold MultipleChoiceMatching.WellFormed MultipleChoiceMatching.edgeList; decide,
    ⟨SimpleGraph.Coloring.mk (fun v => v) fun h => h.ne⟩,
    fun _ => (List.length_filter_le _ _).trans (by decide), rfl⟩

/-- `twoEdges c₀ c₁` satisfies the restriction: bipartite by parity, two edges in all, and
`2 · 2 = 4`. -/
private theorem twoEdges_wellFormed (c₀ c₁ : ℕ) : WellFormed (twoEdges c₀ c₁) := by
  refine ⟨⟨by simp [MultipleChoiceMatching.edgeList], by simp [MultipleChoiceMatching.edgeList],
    by show 0 < 2; decide⟩,
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨(v : ℕ) % 2, Nat.mod_lt _ (by decide)⟩) fun {a b} h => ?_⟩,
    fun _ => (List.length_filter_le _ _).trans le_rfl, rfl⟩
  rw [twoEdges_adj] at h
  simp only [ne_eq, Fin.ext_iff] at h ⊢
  have := a.isLt
  have := b.isLt
  omega

/-- The decision problem accepts the encoding of `oneEdge 2`. -/
example : multipleChoiceMatchingBipartiteDec (bitEncode (oneEdge 2)) = true :=
  (dec_bitEncode _).2 ⟨oneEdge_wellFormed, oneEdge_feasible⟩

/-- Two disjoint edges in one class are rejected: no matching of `K = 2` edges uses at most one
edge of the class. -/
example : WellFormed (twoEdges 0 0) ∧
    multipleChoiceMatchingBipartiteDec (bitEncode (twoEdges 0 0)) = false :=
  ⟨twoEdges_wellFormed 0 0, by
    simp [multipleChoiceMatchingBipartiteDec, bitDecode_bitEncode, twoEdges_same_infeasible]⟩

/-- The same edges in two classes are accepted. -/
example : multipleChoiceMatchingBipartiteDec (bitEncode (twoEdges 0 1)) = true :=
  (dec_bitEncode _).2 ⟨twoEdges_wellFormed 0 1, twoEdges_distinct_feasible⟩

/-- Malformed: `K = 1` on four vertices, so `2K ≠ |V|`. The parent accepts it, with the single
edge as the matching; the restriction `K = |V|/2` is what rejects it. -/
example : MultipleChoiceMatching.WellFormed ((4, [(0, 1, 0)], 1) : MultipleChoiceMatchingInstance) ∧
    ¬ WellFormed ((4, [(0, 1, 0)], 1) : MultipleChoiceMatchingInstance) :=
  ⟨by unfold MultipleChoiceMatching.WellFormed MultipleChoiceMatching.edgeList; decide,
    fun h => absurd h.2.2.2 (by decide)⟩

/-- Malformed: a class with three edges. -/
example : ¬ WellFormed ((6, [(0, 1, 0), (2, 3, 0), (4, 5, 0)], 3) :
    MultipleChoiceMatchingInstance) :=
  fun h => absurd (h.2.2.1 0) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipleChoiceMatchingBipartiteDec [true] = false := by
  have h : bitDecode (α := MultipleChoiceMatchingInstance) [true] = none := rfl
  simp [multipleChoiceMatchingBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartite
