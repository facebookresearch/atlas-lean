/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Matching.MaximumMatching

/-!
# Endpoint deletion in a maximum matching

On a finite graph, choosing an edge and setting its endpoints aside for the rest of a round
costs at most one match relative to a maximum matching. If one endpoint is a leaf, it costs none.
See Ay, Dang and Kahveci, *Metabolic network alignment in large scale by network compression*
(2012), Lemmas 1 and 2.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Matching

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a b : V}

/-- Delete all edges incident to `a` or `b`. The vertex type is unchanged: both endpoints
become isolated, and all edges between other vertices remain. -/
def afterPair (G : SimpleGraph V) (a b : V) : SimpleGraph V :=
  G.deleteEdges {e | a ∈ e ∨ b ∈ e}

theorem afterPair_adj {u v : V} : (afterPair G a b).Adj u v ↔
    G.Adj u v ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v := by
  simp [afterPair, Sym2.mem_iff, and_assoc]

/-- The matching number of a finite simple graph `G`: the largest number of edges in a matching
of `G`. A maximum matching attains this number; an inclusion-maximal one need not. -/
noncomputable def matchingNum [Finite V] (G : SimpleGraph V) : ℕ :=
  (exists_maximum_matching G).choose.edgeSet.ncard

theorem IsMaximumMatching.ncard_eq_matchingNum [Finite V] {M : G.Subgraph}
    (hM : IsMaximumMatching G M) :
    M.edgeSet.ncard = matchingNum G := hM.ncard_eq (exists_maximum_matching G).choose_spec

theorem ncard_le_matchingNum [Finite V] {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.ncard ≤ matchingNum G := (exists_maximum_matching G).choose_spec.le_ncard hM

private def remainder (M : G.Subgraph) (a b : V) : (afterPair G a b).Subgraph where
  verts := {x | ∃ y, M.Adj x y ∧ (afterPair G a b).Adj x y}
  Adj x y := M.Adj x y ∧ (afterPair G a b).Adj x y
  adj_sub := And.right
  edge_vert h := ⟨_, h⟩
  symm := ⟨fun _ _ h => ⟨M.adj_symm h.1, h.2.symm⟩⟩

private theorem matching_remainder {M : G.Subgraph} (hM : M.IsMatching) :
    (remainder M a b).IsMatching := by
  rintro v ⟨w, hw⟩
  exact ⟨w, hw, fun _ h => hM.eq_of_adj_left h.1 hw.1⟩

private theorem remainder_edges (M : G.Subgraph) : (remainder M a b).edgeSet =
    M.edgeSet \ (M.incidenceSet a ∪ M.incidenceSet b) := by
  ext ⟨x, y⟩
  change M.Adj x y ∧ (afterPair G a b).Adj x y ↔
    M.Adj x y ∧ ¬((M.Adj x y ∧ a ∈ s(x,y)) ∨ (M.Adj x y ∧ b ∈ s(x,y)))
  rw [afterPair, deleteEdges_adj]
  exact ⟨fun ⟨h, _, hn⟩ => ⟨h, fun H => hn (H.imp And.right And.right)⟩,
    fun ⟨h, hn⟩ => ⟨h, M.adj_sub h, fun H => hn (H.imp (And.intro h) (And.intro h))⟩⟩

private theorem incident_eq {M : G.Subgraph} (hM : M.IsMatching) {x : V}
    {e : Sym2 V} (he : e ∈ M.incidenceSet x) :
    e = hM.toEdge ⟨x, M.mem_verts_of_mem_edge he.1 he.2⟩ := by
  obtain ⟨hE, hx⟩ := he
  have h : M.Adj x (Sym2.Mem.other hx) := by
    apply Subgraph.mem_edgeSet.mp
    rwa [Sym2.other_spec hx]
  rw [hM.toEdge_eq_of_adj h]
  exact (Sym2.other_spec hx).symm

private theorem incident_bound [Finite V] {M : G.Subgraph} (hM : M.IsMatching) (x : V) :
    (M.incidenceSet x).ncard ≤ 1 := by
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro e he f hf
  exact (incident_eq hM he).trans (incident_eq hM hf).symm

/-- Remove a matched edge and its endpoints. All other matched partners survive. -/
theorem matching_peel [Finite V] (G : SimpleGraph V) {M : G.Subgraph} (hm : M.IsMatching)
    {u v : V} (edge : M.Adj u v) :
    M.edgeSet.ncard ≤ matchingNum (afterPair G u v) + 1 := by
  classical
  have subset : M.incidenceSet u ⊆ M.incidenceSet v := by
    rintro e he
    have eu := incident_eq hm he
    have uv : s(u, v) ∈ M.incidenceSet u := ⟨Subgraph.mem_edgeSet.mpr edge, Sym2.mem_mk_left ..⟩
    have uv' := incident_eq hm uv
    have same : e = s(u, v) := eu.trans uv'.symm
    exact ⟨he.1, same ▸ Sym2.mem_mk_right ..⟩
  have bound := Set.ncard_le_ncard_sdiff_add_ncard M.edgeSet (M.incidenceSet u ∪ M.incidenceSet v)
  rw [← remainder_edges] at bound
  have left := ncard_le_matchingNum (matching_remainder (a := u) (b := v) hm)
  have right := incident_bound hm v
  rw [Set.union_eq_right.mpr subset] at bound
  exact bound.trans (Nat.add_le_add left right)

private theorem opt_le_residual_add [Finite V] {k : ℕ}
    (h : ∀ M : G.Subgraph, M.IsMatching → (M.incidenceSet a ∪ M.incidenceSet b).ncard ≤ k) :
    matchingNum G ≤ matchingNum (afterPair G a b) + k := by
  obtain ⟨M, hM⟩ := exists_maximum_matching G
  rw [← hM.ncard_eq_matchingNum]
  have hcard := Set.ncard_le_ncard_sdiff_add_ncard M.edgeSet (M.incidenceSet a ∪ M.incidenceSet b)
  rw [← remainder_edges] at hcard
  exact hcard.trans (Nat.add_le_add (ncard_le_matchingNum (matching_remainder hM.1)) (h M hM.1))

/-- On a finite vertex type, deleting every edge incident to either `a` or `b` lowers the
matching number by at most two. The vertices need not be adjacent (Lemma 2). -/
theorem matchingNum_le_afterPair_add_two [Finite V] (G : SimpleGraph V) (a b : V) :
    matchingNum G ≤ matchingNum (afterPair G a b) + 2 := by
  apply opt_le_residual_add
  intro M hM
  exact (Set.ncard_union_le ..).trans (Nat.add_le_add (incident_bound hM a) (incident_bound hM b))

private theorem liftRest_adj {R : (afterPair G a b).Subgraph} {x y : V} :
    (R.map (Hom.ofLE (G.deleteEdges_le _))).Adj x y ↔ R.Adj x y := by
  constructor
  · rintro ⟨_, _, huv, rfl, rfl⟩
    exact huv
  · exact fun h => ⟨_, _, h, rfl, rfl⟩

/-- Add the chosen edge to a subgraph of the residual, on the original vertex type. -/
def putPair (h : G.Adj a b) (R : (afterPair G a b).Subgraph) : G.Subgraph :=
  G.subgraphOfAdj h ⊔ R.map (Hom.ofLE (G.deleteEdges_le _))

theorem putPair_adj (h : G.Adj a b) (R : (afterPair G a b).Subgraph) {x y : V} :
    (putPair h R).Adj x y ↔ s(a,b) = s(x,y) ∨ R.Adj x y := by
  rw [putPair, Subgraph.sup_adj, liftRest_adj, subgraphOfAdj_adj]

theorem putPair_isMatching (h : G.Adj a b) {R : (afterPair G a b).Subgraph}
    (hR : R.IsMatching) : (putPair h R).IsMatching := by
  apply (Subgraph.IsMatching.subgraphOfAdj h).sup (hR.map_ofLE _)
  rw [support_subgraphOfAdj, Set.disjoint_left]
  rintro x hx ⟨y, hy⟩
  have H := afterPair_adj.mp (R.adj_sub (liftRest_adj.mp hy))
  rcases Set.mem_insert_iff.mp hx with rfl | rfl
  · exact H.2.1 rfl
  · exact H.2.2.2.1 rfl

theorem putPair_edges (h : G.Adj a b) (R : (afterPair G a b).Subgraph) :
    (putPair h R).edgeSet = insert s(a,b) R.edgeSet := by
  ext ⟨x, y⟩
  simpa [Set.mem_insert_iff, eq_comm] using (putPair_adj h R (x := x) (y := y))

theorem ncard_putPair [Finite V] (h : G.Adj a b) (R : (afterPair G a b).Subgraph) :
    (putPair h R).edgeSet.ncard = R.edgeSet.ncard + 1 := by
  rw [putPair_edges, Set.ncard_insert_of_notMem]
  intro he
  exact (afterPair_adj.mp (R.adj_sub (Subgraph.mem_edgeSet.mp he))).2.1 rfl

/-- In a finite simple graph, if `b` is the unique neighbor of `a`, the matching number is
exactly one more than that of the graph after deleting all edges at `a` and `b` (Lemma 1). -/
theorem matchingNum_eq_afterPair_add_one [Finite V] (h : G.Adj a b)
    (hleaf : ∀ x, G.Adj a x → x = b) : matchingNum G = matchingNum (afterPair G a b) + 1 := by
  apply le_antisymm
  · apply opt_le_residual_add
    intro M hM
    have hsub : M.incidenceSet a ⊆ M.incidenceSet b := by
      intro e ⟨he, ha⟩
      have he' : s(a, Sym2.Mem.other ha) ∈ M.edgeSet := (Sym2.other_spec ha).symm ▸ he
      have hb := hleaf _ (M.adj_sub (Subgraph.mem_edgeSet.mp he'))
      exact ⟨he, (Sym2.other_spec ha) ▸ hb ▸ Sym2.mem_mk_right a _⟩
    rw [Set.union_eq_right.mpr hsub]
    exact incident_bound hM b
  · obtain ⟨R, hR⟩ := exists_maximum_matching (afterPair G a b)
    simpa [ncard_putPair, hR.ncard_eq_matchingNum] using
      ncard_le_matchingNum (putPair_isMatching h hR.1)

/-- If `b` is the unique neighbor of `a` in a finite simple graph, some maximum matching
contains the edge from `a` to `b`. -/
theorem exists_maximumMatching_with_leaf [Finite V] (h : G.Adj a b)
    (hleaf : ∀ x, G.Adj a x → x = b) : ∃ M : G.Subgraph, IsMaximumMatching G M ∧ M.Adj a b := by
  obtain ⟨R, hR⟩ := exists_maximum_matching (afterPair G a b)
  refine ⟨putPair h R, ⟨putPair_isMatching h hR.1, fun M hM => ?_⟩, (putPair_adj ..).2 (.inl rfl)⟩
  rw [ncard_putPair, hR.ncard_eq_matchingNum, ← matchingNum_eq_afterPair_add_one h hleaf]
  exact ncard_le_matchingNum hM

end MathlibExt.Combinatorics.Matching
