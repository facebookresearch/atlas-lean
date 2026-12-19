/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumMaximalMatching.MinimumMaximalMatchingInstance) :
    minimumMaximalMatchingBipartiteDegreeThreeDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumMaximalMatching.MinimumMaximalMatchingFeasible i := by
  simp [minimumMaximalMatchingBipartiteDegreeThreeDec, bitDecode_bitEncode]

open MinimumMaximalMatching
  (MinimumMaximalMatchingInstance Graph MinimumMaximalMatchingFeasible)

/-- Two disjoint edges `0 - 1` and `2 - 3`; bound `K`. -/
private abbrev twoEdges (K : ℕ) : MinimumMaximalMatchingInstance := (4, [(0, 1), (2, 3)], K)

/-- In `twoEdges`, two vertices are adjacent exactly when they are distinct and in the same
pair. -/
private theorem twoEdges_adj (K : ℕ) (a b : Fin 4) :
    (Graph (twoEdges K)).Adj a b ↔ a ≠ b ∧ (a : ℕ) / 2 = (b : ℕ) / 2 := by
  fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The whole graph `twoEdges` is a matching: every vertex has exactly one neighbor. -/
private theorem top_isMatching (K : ℕ) : (⊤ : (Graph (twoEdges K)).Subgraph).IsMatching := by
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
private theorem edgeSet_sub (K : ℕ) : (Graph (twoEdges K)).edgeSet ⊆ {s(0, 1), s(2, 3)} := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, twoEdges_adj] at he
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

/-- The two edges form a maximal matching of size `2`. -/
private theorem twoEdges_two_feasible : MinimumMaximalMatchingFeasible (twoEdges 2) := by
  refine ⟨⊤, top_isMatching 2, ?_, fun u v h hn => absurd (SimpleGraph.Subgraph.top_adj.2 h) hn⟩
  rw [SimpleGraph.Subgraph.edgeSet_top]
  exact (Set.ncard_le_ncard (edgeSet_sub 2)).trans (Set.ncard_pair (by decide)).le

/-- A maximal matching must contain both edges, since an edge left out shares an endpoint only
with itself; so no maximal matching has `1` edge. -/
private theorem twoEdges_one_infeasible : ¬ MinimumMaximalMatchingFeasible (twoEdges 1) := by
  rintro ⟨M, -, hcard, hmax⟩
  have forced : ∀ a b : Fin 4, (Graph (twoEdges 1)).Adj a b → M.Adj a b := by
    intro a b hab
    by_contra hn
    have ha := a.isLt
    have hb := b.isLt
    obtain ⟨w, hw | hw⟩ := hmax a b hab hn
    · have h1 := M.adj_sub hw
      rw [twoEdges_adj] at hab h1
      simp only [ne_eq, Fin.ext_iff] at hab h1
      have hw' := w.isLt
      have : w = b := by rw [Fin.ext_iff]; omega
      exact hn (this ▸ hw)
    · have h1 := M.adj_sub hw
      rw [twoEdges_adj] at hab h1
      simp only [ne_eq, Fin.ext_iff] at hab h1
      have hw' := w.isLt
      have : w = a := by rw [Fin.ext_iff]; omega
      exact hn (this ▸ hw).symm
  have hsub : ({s(0, 1), s(2, 3)} : Set (Sym2 (Fin 4))) ⊆ M.edgeSet := by
    intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact SimpleGraph.Subgraph.mem_edgeSet.2 (forced 0 1 (by rw [twoEdges_adj]; decide))
    · exact SimpleGraph.Subgraph.mem_edgeSet.2 (forced 2 3 (by rw [twoEdges_adj]; decide))
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair (by decide)] at this
  have : M.edgeSet.ncard ≤ 1 := hcard
  omega

/-- `twoEdges` is bipartite: color each vertex by its parity. -/
private theorem twoEdges_bipartite (K : ℕ) : (Graph (twoEdges K)).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v => ⟨(v : ℕ) % 2, Nat.mod_lt _ (by decide)⟩) fun {a b} h => by
    rw [twoEdges_adj] at h
    simp only [ne_eq, Fin.ext_iff] at h ⊢
    have := a.isLt
    have := b.isLt
    omega⟩

open Classical in
/-- Every vertex of a graph on four vertices has at most three neighbors. -/
private theorem degree_le_three (G : SimpleGraph (Fin 4)) (v : Fin 4) : G.degree v ≤ 3 := by
  have := G.degree_lt_card_verts v
  simp only [Fintype.card_fin] at this
  omega

/-- `twoEdges K` satisfies the restriction for `0 < K ≤ 2`. -/
private theorem twoEdges_wellFormed (K : ℕ) (h0 : 0 < K) (h2 : K ≤ 2) :
    WellFormed (twoEdges K) :=
  ⟨⟨⟨by dsimp only; decide, by dsimp only; decide⟩, h0, h2⟩, twoEdges_bipartite K,
    degree_le_three _⟩

/-- The decision problem accepts the encoding of `twoEdges 2`. -/
example : minimumMaximalMatchingBipartiteDegreeThreeDec (bitEncode (twoEdges 2)) = true :=
  (dec_bitEncode _).2 ⟨twoEdges_wellFormed 2 (by decide) le_rfl, twoEdges_two_feasible⟩

/-- It rejects the encoding of the well-formed instance `twoEdges 1`. -/
example : WellFormed (twoEdges 1) ∧
    minimumMaximalMatchingBipartiteDegreeThreeDec (bitEncode (twoEdges 1)) = false :=
  ⟨twoEdges_wellFormed 1 (by decide) (by decide), by
    simp [minimumMaximalMatchingBipartiteDegreeThreeDec, bitDecode_bitEncode,
      twoEdges_one_infeasible]⟩

/-- Malformed: the bound `3` exceeds the number of edges. The graph is in the class and a
maximal matching of size `2` is within the bound, so only the parent's `K ≤ |E|` rejects it. -/
example : MinimumMaximalMatchingFeasible (twoEdges 3) ∧
    minimumMaximalMatchingBipartiteDegreeThreeDec (bitEncode (twoEdges 3)) = false := by
  have hw : ¬ WellFormed (twoEdges 3) := fun h => absurd h.1.2.2 (by decide)
  obtain ⟨M, hM, hcard, hmax⟩ := twoEdges_two_feasible
  exact ⟨⟨M, hM, hcard.trans (by decide), hmax⟩, by
    simp [minimumMaximalMatchingBipartiteDegreeThreeDec, bitDecode_bitEncode, hw]⟩

/-- The triangle on vertices `0, 1, 2`, bound `1`. -/
private abbrev triangle : MinimumMaximalMatchingInstance := (3, [(0, 1), (1, 2), (0, 2)], 1)

/-- The triangle is a well-formed parent instance, but it is not bipartite, so the restriction
rejects it: two colors cannot separate three pairwise adjacent vertices. -/
example : MinimumMaximalMatching.WellFormed triangle ∧ ¬ WellFormed triangle := by
  refine ⟨by unfold MinimumMaximalMatching.WellFormed; decide, ?_⟩
  rintro ⟨-, ⟨c⟩, -⟩
  have adj : ∀ a b : Fin 3, a ≠ b → (Graph triangle).Adj a b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h01 := c.valid (adj 0 1 (by decide))
  have h12 := c.valid (adj 1 2 (by decide))
  have h02 := c.valid (adj 0 2 (by decide))
  have := (c 0).isLt
  have := (c 1).isLt
  have := (c 2).isLt
  simp only [ne_eq, Fin.ext_iff] at h01 h12 h02
  omega

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumMaximalMatchingBipartiteDegreeThreeDec [true] = false := by
  have h : bitDecode (α := MinimumMaximalMatching.MinimumMaximalMatchingInstance) [true] = none :=
    rfl
  simp [minimumMaximalMatchingBipartiteDegreeThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThree
