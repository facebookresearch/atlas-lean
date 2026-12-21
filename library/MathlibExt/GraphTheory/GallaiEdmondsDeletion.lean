/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matching.EndpointDeletion
public import MathlibExt.Combinatorics.Matching.GallaiEdmonds

/-!
# The Gallai–Edmonds partition by vertex deletion

A single deletion either preserves the matching number or lowers it by one. We use addition
rather than truncated subtraction so that the two cases remain distinct even on edgeless
graphs. For a set of deletions, equality requires *one* maximum matching that misses the
entire set, not a separate maximum matching for each vertex.
-/

public section

namespace MathlibExt.Combinatorics.Matching

open SimpleGraph GallaiEdmonds

variable {V : Type*} {G : SimpleGraph V}

private abbrev inc (G : SimpleGraph V) (S : Set V) := (Embedding.induce (G := G) S).toHom

private theorem lift_count (S : Set V) (N : (G.induce S).Subgraph) :
    (N.map (inc G S)).edgeSet.ncard = N.edgeSet.ncard := by
  rw [Subgraph.edgeSet_map]
  exact Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)

private theorem lift_in (S : Set V) (N : (G.induce S).Subgraph) : (N.map (inc G S)).verts ⊆ S := by
  rintro _ ⟨x, _, rfl⟩; exact x.property

-- Restriction must discard isolated former partners of deleted vertices.
private def restrictEdges (M : G.Subgraph) (S : Set V) : (G.induce S).Subgraph where
  verts := {x | ∃ y : S, M.Adj x y}
  Adj x y := M.Adj x y
  adj_sub := fun h ↦ M.adj_sub h
  edge_vert := fun h ↦ ⟨_, h⟩
  symm := ⟨fun _ _ h ↦ h.symm⟩

private theorem restrict_matching {M : G.Subgraph} (hm : M.IsMatching) (S : Set V) :
    (restrictEdges M S).IsMatching := by
  rintro x ⟨y, hy⟩; exact ⟨y, hy, fun z hz ↦ Subtype.ext (hm.eq_of_adj_left hz hy)⟩

private abbrev hits (S : Set V) := {e : Sym2 V | ∃ x ∈ e, x ∈ S}

private theorem restrict_count (M : G.Subgraph) (S : Set V) :
    (restrictEdges M Sᶜ).edgeSet.ncard = (M.edgeSet \ hits S).ncard := by
  let N := restrictEdges M Sᶜ
  have image : Sym2.map (Subtype.val : ↥(Sᶜ : Set V) → V) '' N.edgeSet = M.edgeSet \ hits S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨x, y⟩, hx, rfl⟩; refine ⟨hx, ?_⟩
      rintro ⟨v, hv, hS⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact x.property hS
      · exact y.property hS
    · rintro ⟨x, y⟩ ⟨hxy, h⟩
      let a : ↥(Sᶜ : Set V) := ⟨x, fun hx ↦ h ⟨x, Sym2.mem_mk_left x y, hx⟩⟩
      let b : ↥(Sᶜ : Set V) := ⟨y, fun hy ↦ h ⟨y, Sym2.mem_mk_right x y, hy⟩⟩
      exact ⟨s(a, b), hxy, rfl⟩
  rw [← image]
  exact (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm

private theorem lost_le [Finite V] {M : G.Subgraph} (hm : M.IsMatching) (S : Set V) :
    (M.edgeSet ∩ hits S).ncard ≤ S.ncard := by
  classical
  let L := M.edgeSet ∩ hits S
  have has (e : L) : ∃ x : S, x.val ∈ e.val := by
    obtain ⟨x, hx, hs⟩ := e.property.2; exact ⟨⟨x, hs⟩, hx⟩
  let f (e : L) := (has e).choose
  have inj : Function.Injective f := by
    intro e g eq
    let x := (f e).val
    have hx : x ∈ e.val := (has e).choose_spec
    have hy : x ∈ g.val := by change (f e).val ∈ g.val; rw [eq]; exact (has g).choose_spec
    obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp hy
    have ha : M.Adj x u := by change s(x, u) ∈ M.edgeSet; rw [← hu]; exact e.property.1
    have hb : M.Adj x v := by change s(x, v) ∈ M.edgeSet; rw [← hv]; exact g.property.1
    exact Subtype.ext (hu.trans ((hm.eq_of_adj_left ha hb) ▸ hv.symm))
  exact Nat.card_le_card_of_injective f inj

/-- **Loss of matching number under vertex deletion.** Deleting a set $S$ of vertices of a
finite simple graph never increases the maximum matching size and costs at most $|S|$ edges.
Equality with the original size holds exactly when some single maximum matching misses all
vertices of $S$ simultaneously.

Source: N. Immorlica, *Matching: Edmonds–Gallai Decomposition, Edmonds' Algorithm*,
[Lecture 2, proof of Theorem 0.1, Case 1, p. 1](https://immorlica.com/combOpt/lec2.pdf#page=1),
for a single vertex covered by every maximum matching. The bound for arbitrary deleted sets
and the simultaneous-exposure criterion are not stated in the source and are proved here. -/
theorem matchingNum_delete_set [Finite V] (G : SimpleGraph V) (S : Set V) :
    matchingNum (G.induce Sᶜ) ≤ matchingNum G ∧
      matchingNum G ≤ matchingNum (G.induce Sᶜ) + S.ncard ∧
      (matchingNum (G.induce Sᶜ) = matchingNum G ↔
        ∃ M : G.Subgraph, IsMaximumMatching G M ∧ Disjoint M.verts S) := by
  classical
  obtain ⟨N, hn⟩ := exists_maximum_matching (G.induce Sᶜ)
  let L := N.map (inc G Sᶜ)
  have hL : L.IsMatching := hn.1.map _ Subtype.val_injective
  have eqL : L.edgeSet.ncard = matchingNum (G.induce Sᶜ) :=
    (lift_count _ _).trans hn.ncard_eq_matchingNum
  have lower : matchingNum (G.induce Sᶜ) ≤ matchingNum G := eqL ▸ ncard_le_matchingNum hL
  obtain ⟨M, hm⟩ := exists_maximum_matching G
  have partition := Set.ncard_inter_add_ncard_sdiff_eq_ncard M.edgeSet (hits S)
  have hloss := lost_le hm.1 S
  have remain := ncard_le_matchingNum (restrict_matching hm.1 Sᶜ)
  rw [restrict_count] at remain
  rw [hm.ncard_eq_matchingNum] at partition
  refine ⟨lower, by omega, ?_⟩
  constructor
  · intro eq
    exact ⟨L, ⟨hL, fun K hK ↦ (ncard_le_matchingNum hK).trans_eq (eqL.trans eq).symm⟩,
      Set.disjoint_left.mpr (fun x hx ↦ lift_in _ _ hx)⟩
  · rintro ⟨P, hp, dis⟩
    have eq : P.edgeSet \ hits S = P.edgeSet := by
      ext e; refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩; rintro ⟨x, hx, hs⟩
      exact Set.disjoint_left.mp dis (P.mem_verts_of_mem_edge h hx) hs
    have sz := ncard_le_matchingNum (restrict_matching hp.1 Sᶜ)
    rw [restrict_count, eq, hp.ncard_eq_matchingNum] at sz
    exact le_antisymm lower sz

/-- **The Gallai–Edmonds partition by matching-number tests.** A vertex lies in $D$ exactly
when deleting it preserves the matching number. Outside $D$ deletion lowers the number by
exactly one, equivalently every maximum matching covers that vertex. The set $A$ consists of
the vertices with a drop of one that have a neighbor with no drop; $C$ consists of the rest
of the vertices with a drop of one.

Source: N. Immorlica, *Matching: Edmonds–Gallai Decomposition, Edmonds' Algorithm*,
[Lecture 2, proof of Theorem 0.1, Case 1, and the definitions of $D,A,C$, pp. 1–2](https://immorlica.com/combOpt/lec2.pdf#page=1).
The source states the drop for a vertex covered by every maximum matching; the converse for
$D$ and the deletion tests for $A$ and $C$ are not stated there and are proved here. -/
theorem gallaiEdmonds_deletion_tests [Finite V] (G : SimpleGraph V) (v : V) :
    let after := fun x : V ↦ matchingNum (G.induce {x}ᶜ)
    (v ∈ gallaiD G ↔ after v = matchingNum G) ∧
    (v ∉ gallaiD G ↔ after v + 1 = matchingNum G) ∧
    (v ∉ gallaiD G ↔ ∀ M : G.Subgraph, IsMaximumMatching G M → v ∈ M.verts) ∧
    (v ∈ gallaiA G ↔ after v + 1 = matchingNum G ∧ ∃ w, G.Adj v w ∧ after w = matchingNum G) ∧
    (v ∈ gallaiC G ↔ after v + 1 = matchingNum G ∧
      ∀ w, G.Adj v w → after w + 1 = matchingNum G) := by
  intro after
  classical
  have hd (x : V) : x ∈ gallaiD G ↔ after x = matchingNum G := by
    simpa [mem_gallaiD] using (matchingNum_delete_set G {x}).2.2.symm
  have drop (x : V) : x ∉ gallaiD G ↔ after x + 1 = matchingNum G := by
    obtain ⟨lo, hi, _⟩ := matchingNum_delete_set G {x}
    change matchingNum G ≤ after x + _ at hi
    rw [Set.ncard_singleton] at hi; change after x ≤ matchingNum G at lo
    rw [hd]; omega
  refine ⟨hd v, drop v, ?_, ?_, ?_⟩
  · simp only [mem_gallaiD, not_exists, not_and, not_not]
  · rw [mem_gallaiA, drop v]; apply and_congr_right'
    exact exists_congr fun w ↦ by rw [hd, G.adj_comm w v, and_comm]
  · rw [mem_gallaiC, mem_gallaiA]; simp only [← drop]
    constructor
    · rintro ⟨h, hn⟩; exact ⟨h, fun w hw hdw ↦ hn ⟨h, w, hdw, hw.symm⟩⟩
    · rintro ⟨h, hn⟩; exact ⟨h, fun ⟨_, w, hw, edge⟩ ↦ hn w edge.symm hw⟩

/-- **Maximum matching size with prescribed edges and missed vertices.** Fix a matching $F$
and a set $S$ disjoint from its vertices. Among matchings containing $F$ and missing $S$, the
largest size is $|F|+\nu(G-(V(F)\cup S))$. This size is attained and is at most $|F|+|S|$
below the unconstrained matching number.

Source: T. Tassa, *Finding All Maximally-Matchable Edges in a Bipartite Graph*,
[Appendix A, Theorem A.1 and its proof, p. 12](https://www.openu.ac.il/lists/mediaserver_documents/personalsites/tamirtassa/maxmatch.pdf#page=12),
for extending a prescribed matching by disjoint edges in bipartite graphs. The exact residual
optimum, the missed-vertex constraint and the extension to non-bipartite graphs are not stated
in the source and are proved here. -/
theorem matching_extension_optimum [Finite V] {F : G.Subgraph} (hf : F.IsMatching)
    (S : Set V) (hs : Disjoint F.verts S) :
    let opt := F.edgeSet.ncard + matchingNum (G.induce (F.verts ∪ S)ᶜ)
    IsGreatest {n : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ F ≤ M ∧ Disjoint M.verts S ∧
      M.edgeSet.ncard = n} opt ∧ matchingNum G ≤ opt + F.edgeSet.ncard + S.ncard := by
  intro opt
  let T := F.verts ∪ S
  obtain ⟨N, hn⟩ := exists_maximum_matching (G.induce Tᶜ)
  let L := N.map (inc G Tᶜ)
  have hL : L.IsMatching := hn.1.map _ Subtype.val_injective
  have no {x : V} (hx : x ∈ L.verts) : x ∉ T := lift_in _ _ hx
  have dv : Disjoint F.verts L.verts := Set.disjoint_left.mpr (fun _ a b ↦ no b (.inl a))
  have de : Disjoint F.edgeSet L.edgeSet := by
    apply Set.disjoint_left.mpr; rintro ⟨x, y⟩ a b
    exact Set.disjoint_left.mp dv (F.edge_vert a) (L.edge_vert b)
  have eqL : L.edgeSet.ncard = matchingNum (G.induce Tᶜ) :=
    (lift_count _ _).trans hn.ncard_eq_matchingNum
  have loss := (matchingNum_delete_set G T).2.1
  have cardT : T.ncard = 2 * F.edgeSet.ncard + S.ncard := by
    rw [Set.ncard_union_eq hs, matching_verts_ncard_eq G hf]
  rw [cardT] at loss
  refine ⟨?_, by dsimp [opt]; change matchingNum G ≤ _ + matchingNum (G.induce Tᶜ) + _ + _; omega⟩
  constructor
  · refine ⟨F ⊔ L, hf.sup hL (dv.mono F.support_subset_verts L.support_subset_verts), le_sup_left,
      ?_, ?_⟩
    · rw [Subgraph.verts_sup, Set.disjoint_union_left]; exact ⟨hs, Set.disjoint_left.mpr
        (fun _ hx hin ↦ no hx (.inr hin))⟩
    · rw [Subgraph.edgeSet_sup, Set.ncard_union_eq de, eqL]
  · rintro n ⟨M, hm, hsub, avoid, rfl⟩
    have eq : M.edgeSet ∩ hits T = F.edgeSet := by
      ext e; constructor
      · rintro ⟨he, x, hx, (hin | hin)⟩
        · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
          obtain ⟨w, hfw, _⟩ := hf hin
          change F.Adj x y
          exact (show w = y from hm.eq_of_adj_left (hsub.2 hfw) he) ▸ hfw
        · exact (Set.disjoint_left.mp avoid (M.mem_verts_of_mem_edge he hx) hin).elim
      · rintro he; refine ⟨Subgraph.edgeSet_mono hsub he, ?_⟩
        obtain ⟨x, y⟩ := e
        exact ⟨x, Sym2.mem_mk_left x y, .inl (F.edge_vert he)⟩
    have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard M.edgeSet (hits T)
    have remain := ncard_le_matchingNum (restrict_matching hm Tᶜ)
    rw [restrict_count] at remain; rw [eq] at count
    exact count ▸ Nat.add_le_add_left remain _

/-- **Which edges can be used by a maximum matching?** An edge $uv$ occurs in some maximum
matching exactly when deleting both endpoints lowers the matching number by one. In
particular, every edge incident to a vertex of $D$ occurs in some maximum matching.

Sources:
- T. Tassa, *Finding All Maximally-Matchable Edges in a Bipartite Graph*,
  [Definition 1.1, p. 2, and Appendix A, p. 12](https://www.openu.ac.il/lists/mediaserver_documents/personalsites/tamirtassa/maxmatch.pdf#page=2),
  for maximally-matchable edges and disjoint extensions in bipartite graphs, and Proposition
  2.4(2), p. 5, for edges at an uncovered vertex. Its §3, pp. 8–9, shows the forward direction
  of the endpoint-deletion test for bipartite graphs; the equivalence is not stated in the
  source and is proved here, without bipartiteness.
- For bipartite graphs, the $D$ case is Proposition 2.4(2) of the same paper: an edge at a
  vertex that some maximum matching leaves uncovered lies in some maximum matching. Here it is
  proved for every finite graph, by restricting a maximum matching that misses $u$ to the graph
  without $u$ and $v$, which loses at most its one edge at $v$. -/
theorem maximum_edge_iff_pair_deletion [Finite V] {u v : V} (h : G.Adj u v) :
    ((∃ M : G.Subgraph, IsMaximumMatching G M ∧ M.Adj u v) ↔
      matchingNum (G.induce {u, v}ᶜ) + 1 = matchingNum G) ∧
    (u ∈ gallaiD G → ∃ M : G.Subgraph, IsMaximumMatching G M ∧ M.Adj u v) := by
  classical
  let F := G.subgraphOfAdj h
  have opt := (matching_extension_optimum (Subgraph.IsMatching.subgraphOfAdj h) ∅ (by simp)).1
  have same : (G.subgraphOfAdj h).verts ∪ (∅ : Set V) = {u, v} := by simp [subgraphOfAdj_verts]
  have eqNum := congrArg (fun S : Set V ↦ matchingNum (G.induce Sᶜ)) same
  change matchingNum (G.induce ((G.subgraphOfAdj h).verts ∪ (∅ : Set V))ᶜ) = _ at eqNum
  rw [eqNum, edgeSet_subgraphOfAdj, Set.ncard_singleton] at opt
  obtain ⟨M, hm, ext, _, count⟩ := opt.1
  have witness : (∃ M : G.Subgraph, IsMaximumMatching G M ∧ M.Adj u v) ↔
      matchingNum (G.induce {u, v}ᶜ) + 1 = matchingNum G := by
    constructor
    · rintro ⟨P, hp, he⟩
      have le : F ≤ P := subgraphOfAdj_le_of_adj P he
      have := opt.2 ⟨P, hp.1, le, by simp, rfl⟩
      rw [hp.ncard_eq_matchingNum] at this
      have := ncard_le_matchingNum hm; omega
    · intro eq
      exact ⟨M, ⟨hm, fun P hp ↦ (ncard_le_matchingNum hp).trans (by omega)⟩,
        (subgraphOfAdj_le_iff h M).mp ext⟩
  refine ⟨witness, ?_⟩
  intro hu
  obtain ⟨P, hp, free⟩ := (mem_gallaiD G u).mp hu
  have lose : (P.edgeSet ∩ hits {u, v}).ncard ≤ 1 := by
    have sub : P.edgeSet ∩ hits {u, v} ⊆ P.edgeSet ∩ hits {v} := by
      rintro e ⟨he, x, hx, (hxu | hxv)⟩
      · exact (free (hxu ▸ P.mem_verts_of_mem_edge he hx)).elim
      · exact ⟨he, x, hx, hxv⟩
    exact (Set.ncard_le_ncard sub).trans (by
      simpa only [Set.ncard_singleton] using lost_le hp.1 {v})
  have rem := ncard_le_matchingNum (restrict_matching hp.1 ({u, v} : Set V)ᶜ)
  rw [restrict_count] at rem
  have part := Set.ncard_inter_add_ncard_sdiff_eq_ncard P.edgeSet (hits {u, v})
  rw [hp.ncard_eq_matchingNum] at part
  have := ncard_le_matchingNum hm
  apply witness.mpr; omega

end MathlibExt.Combinatorics.Matching
