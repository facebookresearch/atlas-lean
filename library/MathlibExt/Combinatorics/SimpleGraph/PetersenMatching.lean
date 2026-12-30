/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Order.CompletePartialOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.PetersenMatchingWanted

/-!
# Petersen's theorem
-/

private lemma neighbor_of_mem_image_supp
    {V : Type*} (G : SimpleGraph V)
    (u : Set V) (c : ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents)
    {x y : V} (hx : x ∈ Subtype.val '' c.val.supp)
    (hadj : G.Adj x y) (hy : y ∉ u) :
    y ∈ Subtype.val '' c.val.supp := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hy' : y ∈ ((⊤ : G.Subgraph).deleteVerts u).verts := ⟨Set.mem_univ _, hy⟩
  exact ⟨⟨y, hy'⟩, c.val.mem_supp_of_adj_mem_supp hz ⟨z.property, hy', hadj⟩, rfl⟩

/-- An edge `e` of a simple graph `G` between a vertex set `S` and its complement
can be written with its endpoint in `S` first. -/
private lemma boundary_endpoints {V : Type*} {G : SimpleGraph V} {S : Set V} {e : Sym2 V}
    (he : e ∈ (G.between S Sᶜ).edgeSet) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ e = s(x, y) := by
  rcases e with ⟨x, y⟩
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.between_adj] at he
  rcases he with ⟨hxy, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · exact ⟨x, hx, y, hy, hxy, rfl⟩
  · exact ⟨y, hy, x, hx, hxy.symm, Sym2.eq_swap⟩

/-- In a finite `3`-regular simple graph `G` with decidable adjacency, an odd-sized vertex
set `S` with decidable membership has an odd number of edges to its complement. -/
private lemma boundary_odd
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3)
    (S : Set V) [DecidablePred (· ∈ S)] (hS : Odd S.ncard) :
    Odd (G.between S Sᶜ).edgeFinset.card := by
  classical
  let I := G.between S S
  let B := G.between S Sᶜ
  -- Each internal edge contributes twice to the degree sum on S, each boundary edge once.
  have hdeg : ∀ x ∈ S.toFinset, G.degree x = I.degree x + B.degree x := by
    intro x hx
    rw [Set.mem_toFinset] at hx
    have hi : I.neighborFinset x = (G.neighborFinset x).filter (· ∈ S) := by
      ext y
      simp [I, SimpleGraph.between_adj, hx]
    have hb : B.neighborFinset x = (G.neighborFinset x).filter (· ∉ S) := by
      ext y
      simp [B, SimpleGraph.between_adj, hx]
    rw [← I.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree, hi, hb,
      Finset.card_filter_add_card_filter_not, G.card_neighborFinset_eq_degree]
  have hi : ∑ x ∈ S.toFinset, I.degree x = 2 * I.edgeFinset.card := by
    rw [← I.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hx
    rw [Set.mem_toFinset] at hx
    exact (I.degree_eq_zero x).mpr fun y => by simp [I, SimpleGraph.between_adj, hx]
  have hb : ∑ x ∈ S.toFinset, B.degree x = B.edgeFinset.card := by
    apply SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges (t := Sᶜ.toFinset)
    rw [Set.coe_toFinset, Set.coe_toFinset]
    exact SimpleGraph.between_isBipartiteWith disjoint_compl_right
  have hodd : Odd (∑ x ∈ S.toFinset, G.degree x) := by
    rw [Finset.sum_const_nat (fun x _ => hreg.degree_eq x), ← Set.ncard_eq_toFinset_card']
    exact hS.mul ⟨1, rfl⟩
  rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib, hi, hb, Nat.odd_add'] at hodd
  exact hodd.mpr (even_two_mul _)

/-- In a finite simple graph `G` with decidable adjacency and no bridge, a vertex set `S`
with decidable membership cannot have exactly one edge to its complement. -/
private lemma boundary_not_one
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbridge : ∀ e ∈ G.edgeSet, ¬G.IsBridge e)
    (S : Set V) [DecidablePred (· ∈ S)] :
    (G.between S Sᶜ).edgeFinset.card ≠ 1 := by
  intro h
  obtain ⟨e, he, unique⟩ := Finset.card_eq_one_iff_existsUnique.mp h
  obtain ⟨x, hx, y, hy, hxy, rfl⟩ := boundary_endpoints (SimpleGraph.mem_edgeFinset.mp he)
  apply hbridge s(x, y) (G.mem_edgeSet.mpr hxy)
  rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
  intro p
  obtain ⟨d, hd, hfst, hsnd⟩ := p.exists_boundary_dart S hx hy
  have hmem : d.edge ∈ (G.between S Sᶜ).edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr ⟨d.adj, Or.inl ⟨hfst, hsnd⟩⟩
  rw [← unique _ hmem]
  exact SimpleGraph.Walk.edge_mem_edges_of_mem_darts hd

/-- **Petersen's theorem on cubic graphs.** Every finite simple graph that is $3$-regular
and has no bridge, that is, no edge whose removal disconnects its endpoints, has a perfect
matching: a set of edges of the graph such that every vertex lies on exactly one of them. -/
theorem petersen_bridgeless_cubic_has_perfect_matching_general
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3)
    (hbridge : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rw [SimpleGraph.tutte]
  intro u hviol
  let O : Finset ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents := Finset.univ
  let S (c : ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents) := Subtype.val '' c.val.supp
  let E c := (G.between (S c) (S c)ᶜ).edgeFinset
  have hthree : ∀ c, 3 ≤ (E c).card := by
    intro c
    have hS : Odd (S c).ncard := by
      unfold S
      rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      exact c.prop
    have hodd : Odd (E c).card := boundary_odd G hreg (S c) hS
    have hne : (E c).card ≠ 1 := boundary_not_one G hbridge (S c)
    obtain ⟨m, hm⟩ := hodd
    omega
  -- Every edge leaving a component ends at a deleted vertex.
  have ends : ∀ c, ∀ e ∈ E c, ∃ x ∈ S c, ∃ y ∈ u, G.Adj x y ∧ e = s(x, y) := by
    intro c e he
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := boundary_endpoints (SimpleGraph.mem_edgeFinset.mp he)
    have hyu : y ∈ u := by
      by_contra h
      exact hy (neighbor_of_mem_image_supp G u c hx hxy h)
    exact ⟨x, hx, y, hyu, hxy, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑O) E := by
    intro c _ d _ hne
    have hcd : Disjoint (S c) (S d) := Set.disjoint_image_of_injective Subtype.val_injective
      (SimpleGraph.pairwise_disjoint_supp_connectedComponent _ (Subtype.val_injective.ne hne))
    refine Finset.disjoint_left.mpr ?_
    intro e hc hd
    obtain ⟨x, hx, y, hy, _, rfl⟩ := ends c e hc
    obtain ⟨z, hz, w, _, _, heq⟩ := ends d _ hd
    rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact Set.disjoint_left.mp hcd hx hz
    · obtain ⟨v, _, rfl⟩ := hz
      exact v.property.2 hy
  have hsub : O.biUnion E ⊆ u.toFinset.biUnion (fun y => G.incidenceFinset y) := by
    refine Finset.biUnion_subset.mpr ?_
    intro c _ e he
    obtain ⟨x, _, y, hy, hxy, rfl⟩ := ends c e he
    exact Finset.mem_biUnion.mpr ⟨y, Set.mem_toFinset.mpr hy,
      SimpleGraph.mem_incidenceFinset.mpr ⟨G.mem_edgeSet.mpr hxy, Sym2.mem_mk_right _ _⟩⟩
  have hcount : O.card * 3 ≤ u.ncard * 3 := calc
    O.card * 3 = ∑ _ ∈ O, 3 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ c ∈ O, (E c).card := Finset.sum_le_sum fun c _ => hthree c
    _ = (O.biUnion E).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (u.toFinset.biUnion (fun y => G.incidenceFinset y)).card := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ u.toFinset, (G.incidenceFinset y).card := Finset.card_biUnion_le
    _ = u.ncard * 3 := by
      rw [Set.ncard_eq_toFinset_card']
      exact Finset.sum_const_nat fun y _ => (G.card_incidenceFinset_eq_degree y).trans
        (hreg.degree_eq y)
  have hlt : u.ncard < O.card := by
    unfold O
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hviol
  omega

set_option linter.unusedDecidableInType false in
/--
**Petersen's perfect matching theorem.** Every finite simple graph that is $3$-regular and
has no bridge, that is, no edge whose removal disconnects its endpoints, has a perfect
matching: a set of edges of the graph such that every vertex lies on exactly one of them.

Proves `Wanted` entry `petersen_bridgeless_cubic_has_perfect_matching`.

Source: J. Petersen, "Die Theorie der regulären graphs", Acta Mathematica 15 (1891), 193-220, DOI
10.1007/BF02392606.
It follows from `petersen_bridgeless_cubic_has_perfect_matching_general`; the instance
`[DecidableEq V]` is unused and keeps the source's shape.
-/
theorem petersen_bridgeless_cubic_has_perfect_matching
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3)
    (hbridge : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  exact petersen_bridgeless_cubic_has_perfect_matching_general G hreg hbridge

end MathlibExt.Combinatorics.SimpleGraph.PetersenMatchingWanted
