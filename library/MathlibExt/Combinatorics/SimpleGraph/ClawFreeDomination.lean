/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.ClawFreeIndependencePoly
public import MathlibExt.Combinatorics.SimpleGraph.Domination
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Independent domination in claw-free graphs

An independent part of a finite dominating set can be retained when the set is made
independent. The key exchange deletes an unprotected endpoint of an internal edge. If
domination fails, the newly undominated vertices form a clique: two nonadjacent ones,
together with the other endpoint of the internal edge, would form the leaves of a claw.
-/

namespace SimpleGraph

open Finset

variable {V W : Type*} {G : SimpleGraph V}

private def covered (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  v ∈ S ∨ ∃ u ∈ S, G.Adj u v

private lemma indep_insert {I : Set V} {p : V} (ind : G.IsIndepSet I)
    (miss : ∀ z ∈ I, ¬G.Adj z p) : G.IsIndepSet (insert p I) := by
  rw [isIndepSet_iff, Set.pairwise_insert]
  exact ⟨ind, fun z hz _ ↦ ⟨fun h ↦ miss z hz h.symm, miss z hz⟩⟩

private lemma normalize (cf : G.IsClawFree) (D I : Finset V) (dom : G.IsDominating D)
    (inc : I ⊆ D) (ind : G.IsIndepSet I) :
    ∃ S : Finset V, I ⊆ S ∧ S.card ≤ D.card ∧ G.IsIndepDominating S := by
  classical
  by_cases good : G.IsIndepSet D
  · exact ⟨D, inc, le_rfl, good, dom⟩
  have ex : ∃ a ∈ D, ∃ b ∈ D, G.Adj a b ∧ a ∉ I := by
    by_contra! h; apply good; intro a ha b hb ne adj
    exact ind (h a ha b hb adj) (h b hb a ha adj.symm) ne adj
  obtain ⟨a, ha, b, hb, ab, ai⟩ := ex
  let R := D.erase a
  have rb : b ∈ R := mem_erase.mpr ⟨ab.ne.symm, hb⟩
  have ir : I ⊆ R := fun z hz => mem_erase.mpr ⟨fun eq => ai (eq ▸ hz), inc hz⟩
  have leftover {v} (h : ¬covered G R v) : G.Adj a v := by
    have vr : v ∉ R := fun hv => h (.inl hv)
    obtain mem | ⟨u, hu, adj⟩ := dom v
    · by_cases eq : v = a
      · subst v; exact False.elim (h (.inr ⟨b, rb, ab.symm⟩))
      · exact False.elim (vr (mem_erase.mpr ⟨eq, mem⟩))
    · by_cases eq : u = a
      · exact eq ▸ adj
      · exact False.elim (h (.inr ⟨u, mem_erase.mpr ⟨eq, hu⟩, adj⟩))
  have dec : R.card - I.card < D.card - I.card := by
    have bound := card_le_card ir; have step : R.card + 1 = D.card := card_erase_add_one ha
    omega
  by_cases okay : G.IsDominating R
  · obtain ⟨S, keep, size, done⟩ := normalize cf R I okay ir ind
    exact ⟨S, keep, size.trans (card_le_card (erase_subset ..)), done⟩
  have ex : ∃ p, ¬covered G R p := by by_contra! all; exact okay all
  obtain ⟨p, hp⟩ := ex
  have pr : p ∉ R := fun h => hp (.inl h)
  have clear {v} (hv : v ∈ R) : ¬G.Adj v p := fun adj => hp (.inr ⟨v, hv, adj⟩)
  have ap := leftover hp
  have replaces : G.IsDominating (insert p R : Finset V) := by
    intro v; by_cases h : covered G R v
    · obtain hv | ⟨y, hy, adj⟩ := h
      · exact .inl (mem_insert_of_mem hv)
      · exact .inr ⟨y, mem_insert_of_mem hy, adj⟩
    by_cases eq : p = v
    · exact .inl (eq ▸ mem_insert_self ..)
    have av := leftover h
    have bv : ¬G.Adj b v := fun adj => h (.inr ⟨b, rb, adj⟩)
    have pv : G.Adj p v := by
      by_contra no; apply cf
      exact ⟨a, b, p, v, ab.ne, ap.ne, av.ne, fun e => pr (e ▸ rb),
        fun e => h (.inl (e ▸ rb)), eq, ab, ap, av, clear rb, bv, no⟩
    exact .inr ⟨p, mem_insert_self .., pv⟩
  -- The new vertex has no neighbor in R, so keeping it from now on costs no independence.
  have pi : p ∉ I := fun h => pr (ir h)
  have size : (insert p R).card = D.card := (card_insert_of_notMem pr).trans (card_erase_add_one ha)
  have down : (insert p R).card - (insert p I).card < D.card - I.card := by
    rw [size, card_insert_of_notMem pi]; omega
  obtain ⟨S, keep, small, done⟩ := normalize cf (insert p R) (insert p I) replaces
    (insert_subset_insert _ ir) (by
      simpa only [coe_insert] using indep_insert ind (fun z hz => clear (ir hz)))
  exact ⟨S, (subset_insert ..).trans keep, small.trans_eq size, done⟩
termination_by D.card - I.card

/-- **Independent domination preserving specified vertices.** In a claw-free simple graph,
let $D$ be a finite dominating set and let $I$ be an independent subset of $D$. There is an
independent dominating set containing $I$ and having at most $|D|$ vertices.

Source: M. Cygan et al., *Dominating Set is Fixed Parameter Tractable in Claw-free Graphs*,
[§2.1, Proposition 5, p. 5](https://arxiv.org/pdf/1011.6239v2#page=5), for finite graphs.
The version with an arbitrary ambient graph and a finite dominating set is not stated there
and is proved here. -/
public theorem IsClawFree.exists_indepDominating_superset (cf : G.IsClawFree)
    {D I : Finset V} (dom : G.IsDominating D) (inc : I ⊆ D) (ind : G.IsIndepSet I) :
    ∃ S : Finset V, I ⊆ S ∧ S.card ≤ D.card ∧ G.IsIndepDominating S :=
  normalize cf D I dom inc ind

/-- **Domination equals independent domination in claw-free graphs.** In every finite
claw-free simple graph the minimum size of a dominating set is also attained by a dominating
set with no edges between its vertices.

Source: M. Dettlaff, M. A. Henning and J. Topp, *Common Domination Perfect Graphs*,
[§1, p. 2](https://arxiv.org/pdf/2208.07092v1#page=2), reporting Allan and Laskar’s 1978
domination-perfection theorem for claw-free graphs. -/
public theorem IsClawFree.indepDominationNumber_eq [Fintype V] (cf : G.IsClawFree) :
    G.indepDominationNumber = G.dominationNumber := by
  obtain ⟨D, size, dom⟩ := G.exists_dominationNumber_eq_card
  obtain ⟨S, _, small, good⟩ := cf.exists_indepDominating_superset (I := ∅) dom (empty_subset _)
    (by simp [isIndepSet_iff])
  obtain ⟨T, tsize, _, tdom⟩ := G.exists_indepDominationNumber_eq_card
  exact le_antisymm ((G.indepDominationNumber_le_card good).trans (small.trans_eq size))
    ((G.dominationNumber_le_card tdom).trans_eq tsize)

/-- **Claw-freeness passes to induced subgraphs.** If a simple graph embeds as an induced
subgraph of a claw-free graph, it is claw-free as well. Neither graph need be finite.

Source: Derived here from the [induced-claw characterization](https://github.com/facebookresearch/atlas-lean/blob/f9e34da2475ade7d9ce7af74a1d17aef8d9713a4/graph/roadmap/GraphTheory/independence-and-domination/independence-polynomial-of-claw-free-graphs/is-claw-free-iff-not-is-ind-contained.md). -/
public theorem IsClawFree.of_isIndContained {H : SimpleGraph W} (cf : G.IsClawFree)
    (emb : H.IsIndContained G) : H.IsClawFree :=
  (isClawFree_iff_not_isIndContained H).mpr
    (fun claw ↦ (isClawFree_iff_not_isIndContained G).mp cf (claw.trans emb))

/-- **Domination perfection of claw-free graphs.** On every finite induced subgraph of a
claw-free simple graph, domination and independent domination have the same minimum size.

Source: M. Dettlaff, M. A. Henning and J. Topp, *Common Domination Perfect Graphs*,
[§1, p. 2](https://arxiv.org/pdf/2208.07092v1#page=2), reporting the hereditary result of
Allan and Laskar (1978).
Allowing an infinite host for the finite induced subgraph is not stated there and is proved here. -/
public theorem IsClawFree.domination_eq_indepDomination_induce (cf : G.IsClawFree)
    (U : Set V) [Fintype U] :
    (G.induce U).dominationNumber = (G.induce U).indepDominationNumber := by
  exact (cf.of_isIndContained ⟨Embedding.induce U⟩).indepDominationNumber_eq.symm

private lemma claw_obstruction : ¬∀ D I : Finset (Fin 4), (starGraph (0 : Fin 4)).IsDominating D →
    I ⊆ D → (starGraph (0 : Fin 4)).IsIndepSet I → ∃ S : Finset (Fin 4), I ⊆ S ∧ S.card ≤ D.card ∧
      (starGraph (0 : Fin 4)).IsIndepDominating S := by
  intro prop
  let D : Finset (Fin 4) := {0, 1}
  let I : Finset (Fin 4) := {1}
  have dom : (starGraph (0 : Fin 4)).IsDominating D := by
    intro v; by_cases eq : v = 0
    · exact .inl (by simp [D, eq])
    · exact .inr ⟨0, by simp [D], starGraph_adj.mpr ⟨Ne.symm eq, .inl rfl⟩⟩
  obtain ⟨S, keep, small, ind, covers⟩ := prop D I dom (by decide) (by simp [I, isIndepSet_iff])
  have one : (1 : Fin 4) ∈ S := keep (by decide : (1 : Fin 4) ∈ I)
  have no : (0 : Fin 4) ∉ S := fun h =>
    ind h one (by decide) (starGraph_adj.mpr ⟨by decide, .inl rfl⟩)
  have leaf (v : Fin 4) (ne : v ≠ 0) : v ∈ S := by
    obtain mem | ⟨u, hu, uv⟩ := covers v
    · exact mem
    · obtain eq | eq := (starGraph_adj.mp uv).2
      · exact False.elim (no (eq ▸ hu))
      · exact False.elim (ne eq)
  have sub : ({1, 2, 3} : Finset (Fin 4)) ⊆ S := fun v hv => leaf v (by grind)
  have := card_le_card sub; have : D.card = 2 := by decide
  have : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
  omega

/-- **Four-vertex test for independent domination preserving specified vertices.** A simple
graph is claw-free exactly when each induced copy on four vertices has the following property:
any independent subset of any dominating set $D$ lies in an independent dominating set of size
at most $|D|$.

Source: M. Cygan et al., *Dominating Set is Fixed Parameter Tractable in Claw-free Graphs*,
[§2.1, Proposition 5, p. 5](https://arxiv.org/pdf/1011.6239v2#page=5), for the forward implication
on finite claw-free graphs. The four-vertex equivalence is not stated there and is proved here. -/
public theorem isClawFree_iff_induced_four_preserves_independent : G.IsClawFree ↔
    ∀ (H : SimpleGraph (Fin 4)), H.IsIndContained G → ∀ D I : Finset (Fin 4), H.IsDominating D →
      I ⊆ D → H.IsIndepSet I → ∃ S : Finset (Fin 4), I ⊆ S ∧ S.card ≤ D.card ∧
        H.IsIndepDominating S := by
  constructor
  · intro cf H emb D I dom inc ind
    exact (cf.of_isIndContained emb).exists_indepDominating_superset dom inc ind
  · intro prop; apply (isClawFree_iff_not_isIndContained G).mpr
    exact fun emb => claw_obstruction (prop _ emb)

/-- **Line graphs are claw-free.** The line graph of a simple graph contains no induced copy
of the four-vertex claw $K_{1,3}$, even when the original graph is infinite.

Source: M. Dettlaff, M. A. Henning and J. Topp, *Common Domination Perfect Graphs*,
[p. 10](https://arxiv.org/pdf/2208.07092v1#page=10), use the claw-freeness of line graphs.
The statement for an arbitrary host is proved here. -/
public theorem isClawFree_lineGraph (G : SimpleGraph V) : G.lineGraph.IsClawFree := by
  rintro ⟨⟨⟨a, b⟩, _⟩, i, j, k, _, _, _, ij, ik, jk, hi, hj, hk, ni, nj, nk⟩
  obtain ⟨_, x, hx, xi⟩ := lineGraph_adj_iff_exists.mp hi
  obtain ⟨_, y, hy, yj⟩ := lineGraph_adj_iff_exists.mp hj
  obtain ⟨_, z, hz, zk⟩ := lineGraph_adj_iff_exists.mp hk
  have xy : x ≠ y := fun eq => ni (lineGraph_adj_iff_exists.mpr ⟨ij, x, xi, eq ▸ yj⟩)
  have xz : x ≠ z := fun eq => nj (lineGraph_adj_iff_exists.mpr ⟨ik, x, xi, eq ▸ zk⟩)
  have yz : y ≠ z := fun eq => nk (lineGraph_adj_iff_exists.mpr ⟨jk, y, yj, eq ▸ zk⟩)
  have := Sym2.mem_iff.mp hx; have := Sym2.mem_iff.mp hy; have := Sym2.mem_iff.mp hz; grind

-- Use no isolated vertices in the subgraph: its vertices are exactly the endpoints.
private def spanEdges (G : SimpleGraph V) (S : Set G.edgeSet) : G.Subgraph where
  verts := {v | ∃ e ∈ S, v ∈ e.val}
  Adj u v := s(u, v) ∈ Subtype.val '' S
  adj_sub := fun {a b} h => by
    obtain ⟨e, _, eq⟩ := h; change s(a, b) ∈ G.edgeSet; rw [← eq]; exact e.property
  edge_vert := fun {a b} ⟨e, he, eq⟩ => ⟨e, he, eq ▸ Sym2.mem_mk_left a b⟩
  symm.symm := fun _ _ h => Sym2.eq_swap ▸ h

private lemma span_edges (G : SimpleGraph V) (S : Set G.edgeSet) :
    (spanEdges G S).edgeSet = Subtype.val '' S := by ext ⟨⟨a, b⟩⟩; rfl

private lemma same_matching_edge {M : G.Subgraph} (hm : M.IsMatching) {e f : Sym2 V}
    (he : e ∈ M.edgeSet) (hf : f ∈ M.edgeSet) {v} (ve : v ∈ e) (vf : v ∈ f) : e = f := by
  obtain ⟨a, rfl⟩ := ve; obtain ⟨b, rfl⟩ := vf
  have eq : a = b := hm.eq_of_adj_left he hf; rw [eq]

private lemma span_matching {S : Set G.edgeSet} (ind : G.lineGraph.IsIndepSet S) :
    (spanEdges G S).IsMatching := by
  rintro v ⟨e, he, hv⟩
  obtain ⟨w, eq⟩ := hv
  refine ⟨w, ⟨e, he, eq⟩, ?_⟩
  rintro y ⟨f, hf, val⟩
  have same : e = f := by
    by_contra ne; exact ind he hf ne (lineGraph_adj_iff_exists.mpr
      ⟨ne, v, eq ▸ Sym2.mem_mk_left .., val ▸ Sym2.mem_mk_left ..⟩)
  have pair : s(v, y) = s(v, w) := val.symm.trans ((congrArg Subtype.val same).symm.trans eq)
  rcases Sym2.eq_iff.mp pair with h | h <;> grind

private lemma maximal_span {S : Set G.edgeSet} (h : G.lineGraph.IsIndepDominating S) :
    Maximal Subgraph.IsMatching (spanEdges G S) := by
  let M := spanEdges G S
  have matchM : M.IsMatching := span_matching h.1
  refine ⟨matchM, fun N hn le => ?_⟩
  have sub : N.edgeSet ⊆ M.edgeSet := by
    intro e he
    let v : G.edgeSet := ⟨e, N.edgeSet_subset he⟩
    have mem (f : G.edgeSet) (hf : f ∈ S) : f.val ∈ M.edgeSet := by
      rw [span_edges]; exact ⟨f, hf, rfl⟩
    obtain hv | ⟨f, hf, adj⟩ := h.2 v
    · exact mem v hv
    · obtain ⟨ne, x, xf, xv⟩ := lineGraph_adj_iff_exists.mp adj
      exact False.elim (ne (Subtype.ext (same_matching_edge hn (Subgraph.edgeSet_mono le (mem f hf))
        he xf xv)))
  have eq := Subgraph.IsMatching.injOn_edgeSet hn matchM (sub.antisymm (Subgraph.edgeSet_mono le))
  exact eq.le

/-- **An edge dominating set can be made into a maximal matching.** If a finite edge set $D$
dominates the edges of a simple graph and $I$ is a pairwise disjoint subfamily of $D$, then
some finite inclusion-maximal matching contains $I$ and has at most $|D|$ edges. Domination and
independence of edge families are expressed in the line graph.

Sources:
- S. Spiro, S. Adriaensen and S. Mattheus, *Incidence-free sets and edge domination in incidence
  graphs*, [§1, p. 1 and §2, p. 3](https://arxiv.org/pdf/2211.14339v1#page=3), for the line-graph
  interpretation and the minimum-size identity implied by the observation of Yannakakis
  and Gavril.
- M. Cygan et al., *Dominating Set is Fixed Parameter Tractable in Claw-free Graphs*,
  [§2.1, Proposition 5, p. 5](https://arxiv.org/pdf/1011.6239v2#page=5), for preserving an independent
  subset. The edge-family version with a prescribed submatching and possibly infinite host is
  not stated there and is proved here. -/
public theorem exists_maximal_matching_of_edge_dominating (G : SimpleGraph V)
    {D I : Finset G.edgeSet} (dom : G.lineGraph.IsDominating D) (sub : I ⊆ D)
    (ind : G.lineGraph.IsIndepSet I) : ∃ M : G.Subgraph, Maximal Subgraph.IsMatching M ∧
      Subtype.val '' (I : Set G.edgeSet) ⊆ M.edgeSet ∧ M.edgeSet.encard ≤ D.card := by
  obtain ⟨S, keep, small, good⟩ :=
    G.isClawFree_lineGraph.exists_indepDominating_superset dom sub ind
  refine ⟨spanEdges G S, maximal_span good, ?_, ?_⟩
  · rw [span_edges]; exact Set.image_mono keep
  · rw [span_edges, Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast small

private abbrev family (M : G.Subgraph) : Set G.edgeSet := {e | e.val ∈ M.edgeSet}

private lemma dom_of_maximal {M : G.Subgraph} (hm : Maximal Subgraph.IsMatching M) :
    G.lineGraph.IsDominating (family M) := by
  rintro ⟨⟨u, v⟩, huv⟩
  by_contra! fail
  have adj : G.Adj u v := huv
  let P := G.subgraphOfAdj adj
  have free (z : V) (hz : z ∈ s(u, v)) : z ∉ M.support := by
    intro hmz; obtain ⟨w, hw⟩ := M.mem_support.mp hmz
    let f : G.edgeSet := ⟨s(z, w), M.adj_sub hw⟩
    have hf : f ∈ family M := hw
    have ne : f ≠ ⟨s(u, v), huv⟩ := fun eq ↦ fail.1 (eq ▸ hf)
    exact fail.2 f hf (lineGraph_adj_iff_exists.mpr ⟨ne, z, Sym2.mem_mk_left .., hz⟩)
  have dis : Disjoint M.support P.support := by
    apply Set.disjoint_left.mpr; intro z hz hp
    have hz' := P.support_subset_verts hp
    change z ∈ ({u, v} : Set V) at hz'
    exact free z (Sym2.mem_iff.mpr hz') hz
  have le := hm.2 (hm.1.sup (Subgraph.IsMatching.subgraphOfAdj adj) dis)
    le_sup_left
  exact fail.1 (le.2 (show (M ⊔ P).Adj u v from .inr (subgraphOfAdj_adj_self adj)))

/-- **Maximal matchings are precisely the edge-dominating matchings.** A matching in a
simple graph is inclusion-maximal if and only if every edge is in the matching or shares
an endpoint with an edge in the matching.

Source: S. Spiro, S. Adriaensen and S. Mattheus, *Incidence-free sets and edge domination in
incidence graphs*, [§2, p. 3](https://arxiv.org/pdf/2211.14339v1#page=3), for the maximality observation for
finite graphs. The arbitrary-graph statement is proved here. -/
public theorem Subgraph.IsMatching.maximal_iff_edge_dominating {M : G.Subgraph}
    (hm : M.IsMatching) : Maximal Subgraph.IsMatching M ↔
      G.lineGraph.IsDominating {e : G.edgeSet | e.val ∈ M.edgeSet} := by
  refine ⟨dom_of_maximal, fun dom => ?_⟩
  have h : G.lineGraph.IsIndepDominating (family M) := by
    refine ⟨?_, dom⟩; intro e he f hf ne adj
    obtain ⟨_, v, ve, vf⟩ := lineGraph_adj_iff_exists.mp adj
    exact ne (Subtype.ext (same_matching_edge hm he hf ve vf))
  have maxM := maximal_span h
  have eq : spanEdges G (family M) = M := by
    apply Subgraph.IsMatching.injOn_edgeSet maxM.1 hm; rw [span_edges]
    ext e; exact ⟨fun ⟨_, he, val⟩ => val ▸ he, fun he => ⟨⟨e, M.edgeSet_subset he⟩, he, rfl⟩⟩
  exact eq ▸ maxM

/-- **Edge domination equals minimum maximal matching size.** In a simple graph with finitely
many edges, the minimum size of an inclusion-maximal matching equals the edge domination number,
that is, the domination number of its line graph.

Source: S. Spiro, S. Adriaensen and S. Mattheus, *Incidence-free sets and edge domination in
incidence graphs*, [§1, p. 1 and §2, p. 3](https://arxiv.org/pdf/2211.14339v1#page=3), for the line-graph interpretation
and the observation of Yannakakis and Gavril implying this equality. The extension to infinitely
many isolated vertices is proved here. -/
public theorem lineGraph_dominationNumber_eq_min_maximal_matching (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.lineGraph.dominationNumber =
      sInf {k | ∃ M : G.Subgraph, Maximal Subgraph.IsMatching M ∧ M.edgeSet.ncard = k} := by
  classical
  have bound (M : G.Subgraph) (hm : Maximal Subgraph.IsMatching M) :
      G.lineGraph.dominationNumber ≤ M.edgeSet.ncard := by
    let S := (family M).toFinite.toFinset
    have dom : G.lineGraph.IsDominating S := by simpa [S] using dom_of_maximal hm
    have eq : Subtype.val '' (family M) = M.edgeSet := by
      ext f; exact ⟨fun ⟨e, he, h⟩ => h ▸ he, fun hf => ⟨⟨f, M.edgeSet_subset hf⟩, hf, rfl⟩⟩
    rw [← eq, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card]
    exact G.lineGraph.dominationNumber_le_card dom
  obtain ⟨D, size, dom⟩ := G.lineGraph.exists_dominationNumber_eq_card
  obtain ⟨M, hm, _, small⟩ := G.exists_maximal_matching_of_edge_dominating (I := ∅) dom
    (empty_subset _) (by simp [isIndepSet_iff])
  have hsmall := (Set.encard_le_coe_iff_finite_ncard_le.mp small).2
  refine le_antisymm ?_ ((Nat.sInf_le (s := {k | ∃ N : G.Subgraph,
    Maximal Subgraph.IsMatching N ∧ N.edgeSet.ncard = k}) ⟨M, hm, rfl⟩).trans
      (hsmall.trans_eq size))
  obtain ⟨N, hn, eq⟩ := Nat.sInf_mem (s := {k | ∃ M : G.Subgraph,
    Maximal Subgraph.IsMatching M ∧ M.edgeSet.ncard = k}) ⟨_, M, hm, rfl⟩
  exact (bound N hn).trans_eq eq

end SimpleGraph
