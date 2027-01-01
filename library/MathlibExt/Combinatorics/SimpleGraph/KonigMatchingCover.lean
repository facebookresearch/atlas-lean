/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Combinatorics.SimpleGraph.Hall

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCoverWanted

/-!
# Kőnig's theorem — matching-cover equality

Finite bipartite: max matching size = min vertex cover size.
Source: D. Kőnig, Mat. Fiz. Lapok 38 (1931); J. Egerváry (1931).
-/

open _root_.SimpleGraph

/-- On a finite vertex type, for disjoint `A` and `B` such that every `s ⊆ A` has at least
`s.ncard` neighbours in `B`, Hall's theorem applied to the edges between `A` and `B` gives a
matching of size `A.ncard` supported in `A ∪ B`. -/
private lemma konig_hall_match {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hAB : Disjoint A B)
    (hHall : ∀ s ⊆ A, s.ncard ≤ ((⋃ x ∈ s, G.neighborSet x) ∩ B).ncard) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = A.ncard ∧ M.support ⊆ A ∪ B := by
  classical
  have := Fintype.ofFinite V
  have hb : (G.between A B).IsBipartiteWith A B := between_isBipartiteWith hAB
  have hall : ∀ s ⊆ A, s.ncard ≤ (⋃ x ∈ s, (G.between A B).neighborSet x).ncard := by
    intro s hs
    refine (hHall s hs).trans (Set.ncard_le_ncard ?_)
    rintro y ⟨hy, hyB⟩
    obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_biUnion hx (between_adj.mpr ⟨hxy, Or.inl ⟨hs hx, hyB⟩⟩)
  obtain ⟨M, hA, hM⟩ := exists_isMatching_of_forall_ncard_le hb hall
  have hparts : M.spanningCoe.IsBipartiteWith A B :=
    ⟨hAB, fun _ _ hxy => hb.mem_of_adj (M.adj_sub hxy)⟩
  refine ⟨_, hM.map_ofLE between_le, ?_, ?_⟩
  · have hfin : M.spanningCoe.IsBipartiteWith A.toFinset B.toFinset := by
      simpa only [Set.coe_toFinset] using hparts
    rw [Subgraph.edgeSet_map, Hom.coe_ofLE, Sym2.map_id, Set.image_id,
      ← M.edgeSet_spanningCoe, ← coe_edgeFinset, Set.ncard_coe_finset,
      ← isBipartiteWith_sum_degrees_eq_card_edges hfin]
    calc
      _ = ∑ _ ∈ A.toFinset, 1 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Subgraph.degree_spanningCoe]
        exact Subgraph.isMatching_iff_forall_degree.mp hM x (hA (Set.mem_toFinset.mp hx))
      _ = A.ncard := by simp [Set.ncard_eq_toFinset_card']
  · rw [(hM.map_ofLE between_le).support_eq_verts, Subgraph.map_verts, Hom.coe_ofLE,
      Set.image_id, ← hM.support_eq_verts]
    exact isBipartiteWith_support_subset hparts

/-- **Kőnig's theorem on a finite vertex type.** Let $G$ be a bipartite simple graph on a finite
vertex type $V$. Then there are a matching $M$ in $G$ and a vertex cover $C \subseteq V$ of $G$ such
that the number of edges of $M$ equals the number of vertices in $C$. -/
theorem konig_matching_cover_general {V : Type*} [Finite V] (G : SimpleGraph V)
    (hBip : G.IsBipartite) :
    ∃ (M : G.Subgraph) (C : Set V),
      M.IsMatching ∧ G.IsVertexCover C ∧ M.edgeSet.ncard = C.ncard := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨L, R, hLR⟩ := hBip.exists_isBipartiteWith
  let N (s : Set V) := ⋃ x ∈ s, G.neighborSet x
  have hNR {s : Set V} (hs : s ⊆ L) : N s ⊆ R :=
    Set.iUnion₂_subset fun _ hx => isBipartiteWith_neighborSet_subset hLR (hs hx)
  -- Choose a set of maximum deficiency on the left.
  obtain ⟨⟨S, hS⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun s : {s : Set V // s ⊆ L} => (s.val.ncard : ℤ) - (N s.val).ncard)
    ⟨⟨∅, Set.empty_subset _⟩, Finset.mem_univ _⟩
  have hdef (s : Set V) (hs : s ⊆ L) :
      (s.ncard : ℤ) - (N s).ncard ≤ (S.ncard : ℤ) - (N S).ncard :=
    hmax ⟨s, hs⟩ (Finset.mem_univ _)
  let A := L \ S
  let B := R \ N S
  have hAL : A ⊆ L := Set.sdiff_subset
  have hBR : B ⊆ R := Set.sdiff_subset
  -- Adding `s` to `S` must produce at least `s.ncard` new neighbors.
  have hall₁ : ∀ s ⊆ A, s.ncard ≤ (N s ∩ B).ncard := by
    intro s hs
    have hsL := hs.trans hAL
    have hle := hdef (s ∪ S) (Set.union_subset hsL hS)
    have hunion : N (s ∪ S) = N s ∪ N S := Set.biUnion_union s S G.neighborSet
    rw [Set.ncard_union_eq (Set.disjoint_sdiff_left.mono_left hs), hunion,
      ← Set.ncard_sdiff_add_ncard] at hle
    rw [← Set.inter_sdiff_assoc, Set.inter_eq_self_of_subset_left (hNR hsL)]
    omega
  -- Removing `N s` from `S` leaves no neighbor in `s`.
  have hall₂ : ∀ s ⊆ N S, s.ncard ≤ (N s ∩ S).ncard := by
    intro s hs
    have hle := hdef (S \ N s) (Set.sdiff_subset.trans hS)
    have hsub : N (S \ N s) ⊆ N S \ s := by
      refine Set.iUnion₂_subset fun x hx y hxy => ⟨Set.mem_biUnion hx.1 hxy, ?_⟩
      intro hy
      have hadj : G.Adj x y := hxy
      exact hx.2 (Set.mem_biUnion hy hadj.symm)
    have hbound := Set.ncard_le_ncard hsub
    have hright := Set.ncard_sdiff_add_ncard_of_subset hs
    have hleft := Set.ncard_inter_add_ncard_sdiff_eq_ncard S (N s)
    rw [Set.inter_comm]
    omega
  -- Match the two parts of the cover `A ∪ N S` into disjoint sets `B` and `S`.
  obtain ⟨M₁, hM₁, hc₁, hs₁⟩ :=
    konig_hall_match (G := G) (hLR.disjoint.mono hAL hBR) hall₁
  obtain ⟨M₂, hM₂, hc₂, hs₂⟩ :=
    konig_hall_match (G := G) (hLR.disjoint.symm.mono (hNR hS) hS) hall₂
  have hAN : Disjoint A (N S) := hLR.disjoint.mono hAL (hNR hS)
  have hdisj : Disjoint M₁.support M₂.support := by
    apply Disjoint.mono hs₁ hs₂
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨hAN, Set.disjoint_sdiff_left⟩, ⟨Set.disjoint_sdiff_left, hLR.disjoint.symm.mono hBR hS⟩⟩
  have hedge : Disjoint M₁.edgeSet M₂.edgeSet := by
    rw [← M₁.edgeSet_spanningCoe, ← M₂.edgeSet_spanningCoe, disjoint_edgeSet]
    exact disjoint_of_disjoint_support _ hdisj
  refine ⟨M₁ ⊔ M₂, A ∪ N S, hM₁.sup hM₂ hdisj, ?_, ?_⟩
  · have cover {x y : V} (hx : x ∈ L) (hxy : G.Adj x y) : x ∈ A ∪ N S ∨ y ∈ A ∪ N S := by
      by_cases h : x ∈ S
      · exact Or.inr (Or.inr (Set.mem_biUnion h hxy))
      · exact Or.inl (Or.inl ⟨hx, h⟩)
    intro x y hxy
    rcases hLR.mem_of_adj hxy with ⟨hx, _⟩ | ⟨_, hy⟩
    · exact cover hx hxy
    · exact (cover hy hxy.symm).symm
  · rw [Subgraph.edgeSet_sup, Set.ncard_union_eq hedge, hc₁, hc₂, Set.ncard_union_eq hAN]

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/--
**Kőnig's theorem for finite bipartite graphs.** Every bipartite simple graph $G$ on a finite
vertex type $V$ has a matching $M$ and a vertex cover $C \subseteq V$ such that the number of edges
of $M$ equals the number of vertices in $C$.

Proves `Wanted` entry `konig_matching_cover`.

Source: D. Kőnig (1931); J. Egerváry (1931) weighted form.
It follows from `konig_matching_cover_general`; the instances `[DecidableEq V]` and
`[DecidableRel G.Adj]` are unused and keep the source's shape.
-/
@[nolint unusedArguments]
theorem konig_matching_cover {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) :
    ∃ (M : G.Subgraph) (C : Set V),
      M.IsMatching ∧ G.IsVertexCover C ∧ M.edgeSet.ncard = C.ncard := by
  exact konig_matching_cover_general G hBip

end MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCoverWanted
