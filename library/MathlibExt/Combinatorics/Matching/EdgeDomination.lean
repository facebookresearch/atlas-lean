/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matching.MaximumMatching
public import MathlibExt.Combinatorics.SimpleGraph.Domination
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# Minimum edge domination and minimum maximal matching

Edges dominate themselves as well as edges sharing an endpoint. A clash in a dominating
family can be removed without increasing its size. The resulting family is disjoint and
still dominates every edge, hence is an inclusion-maximal matching.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **An edge-dominating family.** All members are graph edges, and each graph edge
shares a vertex with some member, possibly itself. The empty family dominates an
edgeless graph.

Source: Hols and Kratsch, [§1, p. 1](https://arxiv.org/pdf/1901.03582v1#page=1), for the
edge domination problem on a finite graph. -/
abbrev IsEdgeDominatingFamily (G : SimpleGraph V) (D : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ D, e ∈ G.edgeSet) ∧ G.lineGraph.IsDominating {e : G.edgeSet | e.val ∈ D}

private def Touch (e f : Sym2 V) := ∃ v : V, v ∈ e ∧ v ∈ f
private theorem touch_symm {e f : Sym2 V} (h : Touch e f) : Touch f e := by
  obtain ⟨v, he, hf⟩ := h; exact ⟨v, hf, he⟩
private theorem touch_self (e : Sym2 V) : Touch e e := by
  obtain ⟨a, b⟩ := e; exact ⟨a, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

private theorem dominating_iff {D : Finset (Sym2 V)} :
    G.IsEdgeDominatingFamily D ↔
      (∀ e ∈ D, e ∈ G.edgeSet) ∧ ∀ f ∈ G.edgeSet, ∃ e ∈ D, Touch e f := by
  constructor
  · rintro ⟨valid, dom⟩
    refine ⟨valid, fun f hf => ?_⟩
    rcases dom ⟨f, hf⟩ with mem | ⟨e, mem, adj⟩
    · exact ⟨f, mem, touch_self _⟩
    · exact ⟨e.val, mem, (lineGraph_adj_iff_exists.mp adj).2⟩
  · rintro ⟨valid, cover⟩
    refine ⟨valid, fun f => ?_⟩
    obtain ⟨e, mem, hit⟩ := cover f.val f.property
    by_cases eq : e = f.val
    · exact Or.inl (show f.val ∈ D from eq ▸ mem)
    · exact Or.inr ⟨⟨e, valid _ mem⟩, mem, lineGraph_adj_iff_exists.mpr
        ⟨fun h => eq (congrArg Subtype.val h), hit⟩⟩

-- Both p and q meet e, but neither meets the edge d already touching e. Therefore
-- p and q must meet e at the same one of its two endpoints.
private theorem touch_remaining {e d p q : Sym2 V} (hd : Touch e d) (hp : Touch e p)
    (hq : Touch e q) (np : ¬ Touch d p) (nq : ¬ Touch d q) : Touch p q := by
  obtain ⟨a,b⟩ := e
  obtain ⟨x, hx, xd⟩ := hd; obtain ⟨y, hy, yp⟩ := hp; obtain ⟨z, hz, zq⟩ := hq
  have nxy : x ≠ y := fun h => np ⟨x, xd, h ▸ yp⟩
  have nxz : x ≠ z := fun h => nq ⟨x, xd, h ▸ zq⟩
  simp only [Sym2.mem_iff] at hx hy hz
  have yz : y = z := by grind
  exact ⟨y, yp, yz ▸ zq⟩

private noncomputable def clashes (D : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical exact D.filter (fun e => ∃ f ∈ D, f ≠ e ∧ Touch e f)

private theorem clashing {D : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ clashes D ↔ e ∈ D ∧ ∃ f ∈ D, f ≠ e ∧ Touch e f := by classical simp [clashes]

private theorem normalize (D : Finset (Sym2 V)) (hD : G.IsEdgeDominatingFamily D) :
    ∃ M : Finset (Sym2 V), G.IsEdgeDominatingFamily M ∧ M.card ≤ D.card ∧ clashes M = ∅ := by
  classical
  by_cases no : clashes D = ∅
  · exact ⟨D, hD, le_rfl, no⟩
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr no
  obtain ⟨ed, d, dd, ne, hit⟩ := clashing.mp he
  let R := D.erase e
  have dr : d ∈ R := Finset.mem_erase.mpr ⟨ne, dd⟩
  have sub : R ⊆ D := Finset.erase_subset _ _
  have rgood : ∀ z ∈ R, z ∈ G.edgeSet := fun z hz => hD.1 z (sub hz)
  have descend (M : Finset (Sym2 V)) (hm : G.IsEdgeDominatingFamily M) (size : M.card ≤ D.card)
      (smaller : clashes M ⊆ clashes R) :
      ∃ F, G.IsEdgeDominatingFamily F ∧ F.card ≤ D.card ∧ clashes F = ∅ := by
    have strict : clashes M ⊂ clashes D := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun z hz => ?_, ?_⟩
      · obtain ⟨zr, y, yr, zy, h⟩ := clashing.mp (smaller hz)
        exact clashing.mpr ⟨sub zr, y, sub yr, zy, h⟩
      · intro eq
        have er := (clashing.mp (smaller (eq ▸ he))).1
        exact Finset.notMem_erase e D er
    have decrease := Finset.card_lt_card strict
    obtain ⟨F, hf, le, ind⟩ := normalize M hm
    exact ⟨F, hf, le.trans size, ind⟩
  by_cases covers : ∀ z ∈ G.edgeSet, ∃ f ∈ R, Touch f z
  · exact descend R (dominating_iff.mpr ⟨rgood, covers⟩) (Finset.card_le_card sub) (fun _ h => h)
  push Not at covers
  obtain ⟨p, pg, missed⟩ := covers
  have from_e {q : Sym2 V} (qg : q ∈ G.edgeSet) (hm : ∀ f ∈ R, ¬ Touch f q) : Touch e q := by
    obtain ⟨f, fd, hf⟩ := (dominating_iff.mp hD).2 q qg
    by_cases eq : f = e
    · exact eq ▸ hf
    · exact (hm f (Finset.mem_erase.mpr ⟨eq, fd⟩) hf).elim
  apply descend (insert p R)
  · apply dominating_iff.mpr; constructor
    · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hr
      · exact pg
      · exact rgood _ hr
    · intro q qg; by_cases h : ∃ f ∈ R, Touch f q
      · obtain ⟨f, fr, hh⟩ := h; exact ⟨f, Finset.mem_insert_of_mem fr, hh⟩
      · push Not at h
        exact ⟨p, Finset.mem_insert_self ..,
          touch_remaining hit (from_e pg missed) (from_e qg h) (missed d dr) (h d dr)⟩
  · have sz : R.card = D.card - 1 := Finset.card_erase_of_mem ed
    have := Finset.card_pos.mpr ⟨e, ed⟩; have := Finset.card_insert_le p R; omega
  · intro z hz
    obtain ⟨zm, y, ym, ne, h⟩ := clashing.mp hz
    rcases Finset.mem_insert.mp zm with rfl | zr
    · rcases Finset.mem_insert.mp ym with rfl | yr
      · exact (ne rfl).elim
      · exact (missed y yr (touch_symm h)).elim
    · rcases Finset.mem_insert.mp ym with rfl | yr
      · exact (missed z zr h).elim
      · exact clashing.mpr ⟨zr, y, yr, ne, h⟩
termination_by (clashes D).card

/-- **A finite edge-dominating set gives a maximal matching no larger than itself.** The
ambient graph need not be finite. Every unselected graph edge meets a selected one, so the matching
cannot be extended. Its edges need not belong to the original dominating set.

Source: Dudycz, Lewandowski and Marcinkowski, [§1.1, p. 1](https://arxiv.org/pdf/1811.08506v1#page=1),
for the conversion and its attribution to Yannakakis and Gavril. -/
theorem IsEdgeDominatingFamily.exists_maximal_matching {D : Finset (Sym2 V)}
    (hD : G.IsEdgeDominatingFamily D) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard ≤ D.card ∧
      ∀ u v, G.Adj u v → ¬M.Adj u v → ∃ w, M.Adj u w ∨ M.Adj v w := by
  classical
  obtain ⟨F, hF, le, ind⟩ := normalize D hD
  obtain ⟨M, hm, edges⟩ := MathlibExt.Combinatorics.Matching.exists_matching_with_edgeSet G F hF.1
    (by
      intro e he f hf ne v hv hv'
      have bad := clashing.mpr ⟨he, f, hf, Ne.symm ne, ⟨v, hv, hv'⟩⟩
      simp [ind] at bad)
  refine ⟨M, hm, by simpa [edges] using le, ?_⟩
  intro u v huv _
  obtain ⟨f, hf, x, xf, xv⟩ := (dominating_iff.mp hF).2 s(u,v) huv
  have mf : f ∈ M.edgeSet := edges.symm ▸ hf
  have adj : M.Adj x (Sym2.Mem.other xf) := by
    apply M.mem_edgeSet.mp; rwa [Sym2.other_spec xf]
  rcases Sym2.mem_iff.mp xv with rfl | rfl
  · exact ⟨_, Or.inl adj⟩
  · exact ⟨_, Or.inr adj⟩

/-- **Maximality is exactly endpoint domination for a matching.** A matching is maximal
in the order of subgraphs iff every unselected graph edge has a matched endpoint.

Source: Dudycz et al., [§1.1, p. 1](https://arxiv.org/pdf/1811.08506v1#page=1), for the
edge-domination property of maximal matchings. -/
theorem Subgraph.IsMatching.maximal_iff_incident {M : G.Subgraph} (hm : M.IsMatching) :
    Maximal Subgraph.IsMatching M ↔
      ∀ u v, G.Adj u v → ¬M.Adj u v → ∃ w, M.Adj u w ∨ M.Adj v w := by
  constructor
  · intro max u v uv no
    by_contra h
    have dis : Disjoint M.support (G.subgraphOfAdj uv).support := by
      rw [support_subgraphOfAdj, Set.disjoint_left]
      intro x hx hx'
      obtain ⟨w, hw⟩ := M.mem_support.mp hx
      rcases hx' with eq | eq
      · subst x; exact h ⟨w, .inl hw⟩
      · change x = v at eq; subst x; exact h ⟨w, .inr hw⟩
    have le := max.2 (hm.sup (Subgraph.IsMatching.subgraphOfAdj uv) dis) le_sup_left
    exact no ((le_trans le_sup_right le).2 (G.subgraphOfAdj_adj_self uv))
  · refine fun dom => ⟨hm, ?_⟩
    intro N hn sub
    have same : N.edgeSet = M.edgeSet := by
      apply Set.Subset.antisymm _ (Subgraph.edgeSet_mono sub)
      rintro ⟨u,v⟩ (uv : N.Adj u v)
      by_contra miss
      obtain ⟨w, hu | hv⟩ := dom u v (N.adj_sub uv) miss
      · exact miss ((hn.eq_of_adj_left (sub.2 hu) uv) ▸ hu)
      · exact miss ((hn.eq_of_adj_left (sub.2 hv) uv.symm) ▸ hv.symm)
    exact (Subgraph.IsMatching.injOn_edgeSet hn hm same).le

/-- **The edges of a maximal matching dominate.** In a finite simple graph, take the
edge set of an inclusion-maximal matching. Each graph edge either belongs to it or touches
one of its members.

Source: Dudycz et al., [§1.1, p. 1](https://arxiv.org/pdf/1811.08506v1#page=1). -/
theorem edgeSet_isEdgeDominatingFamily [Finite V] {M : G.Subgraph}
    (hm : Maximal Subgraph.IsMatching M) :
    G.IsEdgeDominatingFamily M.edgeSet.toFinite.toFinset := by
  classical
  apply dominating_iff.mpr; constructor
  · intro e he; exact M.edgeSet_subset ((Set.Finite.mem_toFinset _).mp he)
  · rintro ⟨u,v⟩ (uv : G.Adj u v)
    by_cases sel : M.Adj u v
    · exact ⟨s(u,v), (Set.Finite.mem_toFinset _).mpr sel, touch_self _⟩
    obtain ⟨w, hu | hv⟩ := (hm.1.maximal_iff_incident.mp hm) u v uv sel
    · exact ⟨s(u,w), (Set.Finite.mem_toFinset _).mpr hu, u,
        Sym2.mem_mk_left .., Sym2.mem_mk_left ..⟩
    · exact ⟨s(v,w), (Set.Finite.mem_toFinset _).mpr hv, v,
        Sym2.mem_mk_left .., Sym2.mem_mk_right ..⟩

/-- **Edge domination and minimum maximal matching have identical thresholds.** For
every finite simple graph, including the edgeless graph, there is an edge-dominating set
of size at most `k` iff there is an inclusion-maximal matching with at most `k` edges.

Source: Hols and Kratsch, [§1, first paragraph, p. 1](https://arxiv.org/pdf/1901.03582v1#page=1);
Dudycz et al., [§1.1, p. 1](https://arxiv.org/pdf/1811.08506v1#page=1). -/
theorem edgeDomination_iff_maximalMatching [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (∃ D, G.IsEdgeDominatingFamily D ∧ D.card ≤ k) ↔
      ∃ M : G.Subgraph, Maximal Subgraph.IsMatching M ∧ M.edgeSet.ncard ≤ k := by
  constructor
  · rintro ⟨D, hd, size⟩
    obtain ⟨M, hm, le, dom⟩ := hd.exists_maximal_matching
    exact ⟨M, hm.maximal_iff_incident.mpr dom, le.trans size⟩
  · rintro ⟨M, hm, size⟩
    exact ⟨_, edgeSet_isEdgeDominatingFamily hm, by rwa [← Set.ncard_eq_toFinset_card]⟩

/-- **Some minimum edge-dominating family is a matching.** Every finite simple graph has an
inclusion-maximal matching whose edge count is least both among all edge-dominating
families and among all maximal matchings. Other minimum edge-dominating families need
not themselves be matchings.

Source: Dudycz et al., [§1.1, p. 1](https://arxiv.org/pdf/1811.08506v1#page=1), for the
size-preserving bound from edge domination to maximal matching. -/
theorem exists_minimum_edgeDominating_matching [Finite V] (G : SimpleGraph V) :
    ∃ M : G.Subgraph, Maximal Subgraph.IsMatching M ∧
      IsLeast {k : ℕ | ∃ D, G.IsEdgeDominatingFamily D ∧ D.card = k} M.edgeSet.ncard ∧
      IsLeast {k : ℕ | ∃ N : G.Subgraph, Maximal Subgraph.IsMatching N ∧ N.edgeSet.ncard = k}
        M.edgeSet.ncard := by
  classical
  let P (k : ℕ) := ∃ D, G.IsEdgeDominatingFamily D ∧ D.card ≤ k
  have all : G.IsEdgeDominatingFamily G.edgeSet.toFinite.toFinset := by
    apply dominating_iff.mpr
    refine ⟨fun _ h => (Set.Finite.mem_toFinset _).mp h, fun e he => ?_⟩
    exact ⟨e, (Set.Finite.mem_toFinset _).mpr he, touch_self _⟩
  have ex : ∃ k, P k := ⟨_, _, all, le_rfl⟩
  obtain ⟨M, hm, atMost⟩ := (G.edgeDomination_iff_maximalMatching _).mp (Nat.find_spec ex)
  have low (D) (hd : G.IsEdgeDominatingFamily D) : M.edgeSet.ncard ≤ D.card :=
    atMost.trans (Nat.find_min' ex ⟨D, hd, le_rfl⟩)
  refine ⟨M, hm, ⟨⟨_, edgeSet_isEdgeDominatingFamily hm, (Set.ncard_eq_toFinset_card _).symm⟩,
    ?_⟩, ⟨⟨M, hm, rfl⟩, ?_⟩⟩
  · rintro k ⟨D, hd, rfl⟩; exact low D hd
  · rintro k ⟨N, hn, rfl⟩
    rw [Set.ncard_eq_toFinset_card N.edgeSet]; exact low _ (edgeSet_isEdgeDominatingFamily hn)

end SimpleGraph
