/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Domination
public import MathlibExt.Combinatorics.SimpleGraph.DegreeOneVertices
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Connected domination and leaves of spanning trees

A spanning tree is represented by a tree on the original vertex type whose edges lie in
those of the original graph. Leaves have degree one; a singleton tree does not have a leaf.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G T : SimpleGraph V}

/-- **Connected dominating sets.** The set dominates the graph, and the graph it induces
is connected. In particular it is nonempty. Domination does not require each member to
have a neighbor in the set.

Source: Griggs, [§1, p. 2](https://arxiv.org/pdf/1905.13292v1#page=2), for connected domination. -/
def IsConnectedDominating (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsDominating S ∧ (G.induce S).Connected

/-- **Leaf vertices.** In a finite graph the leaf vertices are those with exactly one
neighbor. A vertex with no neighbors is not a leaf.

Source: Griggs, [§1, p. 1](https://arxiv.org/pdf/1905.13292v1#page=1), for degree-one leaves. -/
noncomputable def leafVertices [Fintype V] (T : SimpleGraph V) : Finset V := by
  classical exact T.degreeOneVertices.toFinset

private lemma mem_leafVertices [Fintype V] (v : V) :
    v ∈ T.leafVertices ↔ ∃! w, T.Adj v w := by
  classical
  rw [leafVertices, Set.mem_toFinset]
  change (T.neighborSet v).ncard = 1 ↔ _
  rw [ncard_neighborSet, degree_eq_one_iff_existsUnique_adj]

/-- **Connected domination number.** For a finite connected graph this is the least
cardinality of a connected dominating set. More generally the natural infimum ranges over
finite connected dominating sets and is zero if none exists.

Source: Griggs, [§1, p. 2](https://arxiv.org/pdf/1905.13292v1#page=2), for the minimum. -/
noncomputable def connectedDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧ G.IsConnectedDominating D}

/-- **Maximum number of leaves in a spanning tree.** For a finite connected graph this is
the largest leaf count of a tree on the same vertices using only edges of the graph.
The natural supremum is zero if no spanning tree exists.

Source: Griggs, [§1, p. 1](https://arxiv.org/pdf/1905.13292v1#page=1), for the maximum. -/
noncomputable def maxSpanningTreeLeaves [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ T.leafVertices.card = k}

private theorem connDom_le {D : Finset V} (hD : G.IsConnectedDominating D) :
    G.connectedDominationNumber ≤ D.card := Nat.sInf_le ⟨D, rfl, hD⟩

private theorem leafCounts_bdd [Fintype V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ T.leafVertices.card = k} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro _ ⟨T, _, _, rfl⟩; exact Finset.card_le_univ _

private theorem leaves_le_max [Fintype V] (sub : T ≤ G) (ht : T.IsTree) :
    T.leafVertices.card ≤ G.maxSpanningTreeLeaves :=
  le_csSup (leafCounts_bdd G) ⟨T, sub, ht, rfl⟩

/-- **A minimum connected dominating set is attained.** Every finite connected graph
has a connected dominating set of size equal to its connected domination number.

Source: Griggs, [§1, p. 2](https://arxiv.org/pdf/1905.13292v1#page=2), for the finite minimum. -/
theorem Connected.exists_minimum_connectedDominating [Finite V] (hg : G.Connected) :
    ∃ D : Finset V, D.card = G.connectedDominationNumber ∧ G.IsConnectedDominating D := by
  classical
  let _ := Fintype.ofFinite V
  let sizes := {k : ℕ | ∃ D : Finset V, D.card = k ∧ G.IsConnectedDominating D}
  have nonempty : sizes.Nonempty := by
    refine ⟨Fintype.card V, Finset.univ, Finset.card_univ, fun _ => Or.inl (by simp), ?_⟩
    rw [Finset.coe_univ]
    exact (induceUnivIso G).connected_iff.mpr hg
  exact Nat.sInf_mem nonempty

/-- **Prescribe leaves outside a connected dominating set.** Some spanning tree uses just
one edge at each vertex outside the given set. Vertices inside the set may be leaves too;
no minimality is assumed. This direction does not need a bound on the graph order.

Source: Griggs, [§1, p. 2](https://arxiv.org/pdf/1905.13292v1#page=2), for attaching the
vertices outside a connected dominating set as leaves. -/
theorem IsConnectedDominating.exists_tree_leaf_outside {D : Set V}
    (hD : G.IsConnectedDominating D) :
    ∃ T ≤ G, T.IsTree ∧ ∀ v ∉ D, ∃! w, T.Adj v w := by
  classical
  obtain ⟨hdom, hconn⟩ := hD
  have hattach : ∀ v ∉ D, ∃ w : D, G.Adj v w := by
    intro v hv
    obtain ⟨w, hw, hwv⟩ := (hdom v).resolve_left hv
    exact ⟨⟨w, hw⟩, hwv.symm⟩
  choose parent hparent using hattach
  let H : SimpleGraph V := {
    Adj v w := G.Adj v w ∧ (∀ hv : v ∉ D, w = parent v hv) ∧ (∀ hw : w ∉ D, v = parent w hw)
    symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h ↦ h.1.ne rfl⟩ }
  let incl : G.induce D →g H :=
    ⟨Subtype.val, fun {v w} h ↦ ⟨h, fun hv ↦ (hv v.prop).elim, fun hw ↦ (hw w.prop).elim⟩⟩
  obtain ⟨r, hr⟩ := (G.induce D).connected_iff_exists_forall_reachable.mp hconn
  have hcore (v : D) : H.Reachable r.val v.val := (hr v).map incl
  have hH : H.Connected := by
    refine H.connected_iff_exists_forall_reachable.mpr ⟨r.val, fun v ↦ ?_⟩
    by_cases hv : v ∈ D
    · exact hcore ⟨v, hv⟩
    · have hedge : H.Adj v (parent v hv) :=
        ⟨hparent v hv, fun _ ↦ rfl, fun hn ↦ (hn (parent v hv).prop).elim⟩
      exact (hcore (parent v hv)).trans hedge.symm.reachable
  obtain ⟨T, hTH, hT⟩ := hH.exists_isTree_le
  refine ⟨T, fun _ _ h ↦ (hTH h).1, hT, fun v hv ↦ ?_⟩
  have : Nontrivial V := nontrivial_of_ne _ _ (hparent v hv).ne
  obtain ⟨w, hw⟩ := hT.connected.preconnected.exists_adj_of_nontrivial v
  exact ⟨w, hw, fun u hu ↦ ((hTH hu).2.1 hv).trans ((hTH hw).2.1 hv).symm⟩

private theorem tree_of_dominating [Fintype V] [DecidableEq V] {D : Finset V}
    (hD : G.IsConnectedDominating D) : ∃ T ≤ G, T.IsTree ∧ Dᶜ ⊆ T.leafVertices := by
  obtain ⟨T, sub, ht, outside⟩ := hD.exists_tree_leaf_outside
  refine ⟨T, sub, ht, fun v hv => ?_⟩
  simpa only [mem_leafVertices] using
    outside v (Finset.mem_compl.mp hv)

private theorem not_existsUnique_adj_of_mem_path {a b x : V} {p : T.Walk a b}
    (hp : p.IsPath) (hx : x ∈ p.support) (ha : x ≠ a) (hb : x ≠ b) : ¬ ∃! w, T.Adj x w := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  cases i with
  | zero => simp at ha
  | succ i =>
    have hlt : i + 1 < p.length := lt_of_le_of_ne hi (fun h ↦ hb (h ▸ p.getVert_length))
    intro hu
    have he := hu.unique (p.adj_getVert_succ (by omega : i < p.length)).symm
      (p.adj_getVert_succ hlt)
    have := hp.getVert_injOn (show i ≤ p.length by omega)
      (show i + 1 + 1 ≤ p.length by omega) he
    omega

private theorem internal_core [Fintype V] (hT : T.IsTree) (hTG : T ≤ G)
    (hcard : 3 ≤ Fintype.card V) :
    let D : Set V := {v | ¬ ∃! w, T.Adj v w}
    (G.induce D).Connected ∧ ∀ v ∉ D, ∃ w ∈ D, G.Adj v w := by
  classical
  intro D
  have hdom : ∀ v ∉ D, ∃ w ∈ D, G.Adj v w := by
    intro v hv
    obtain ⟨w, hvw, hunique⟩ := (not_not.mp hv : ∃! w, T.Adj v w)
    have hlt : ({v, w} : Finset V).card < (Finset.univ : Finset V).card :=
      Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega)
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath v z
    have hs : p.snd = w := hunique _ (p.adj_snd (Walk.not_nil_of_ne (Ne.symm hz.1)))
    refine ⟨w, not_existsUnique_adj_of_mem_path hp ?_ hvw.ne.symm (Ne.symm hz.2), hTG hvw⟩
    exact hs ▸ p.getVert_mem_support 1
  refine ⟨{ preconnected := ?_, nonempty := ?_ }, hdom⟩
  · intro a b
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath a.val b.val
    have hs (x : V) (hx : x ∈ p.support) : x ∈ D := by
      by_cases ha : x = a.val
      · exact ha ▸ a.property
      by_cases hb : x = b.val
      · exact hb ▸ b.property
      exact not_existsUnique_adj_of_mem_path hp hx ha hb
    exact (p.induce D hs).reachable.mono (fun _ _ h ↦ hTG h)
  · obtain ⟨v⟩ := hT.connected.nonempty
    by_cases hv : v ∈ D
    · exact ⟨⟨v, hv⟩⟩
    · obtain ⟨w, hw, _⟩ := hdom v hv
      exact ⟨⟨w, hw⟩⟩

/-- **The internal vertices of a spanning tree are connected and dominating.** For a graph
of order at least three, deleting all degree-one vertices of a spanning tree leaves a
nonempty connected dominating set in the ambient graph.

Source: Griggs, [§1, p. 2](https://arxiv.org/pdf/1905.13292v1#page=2), for the nonleaves
of a spanning tree as a connected dominating set. -/
theorem IsTree.isConnectedDominating_compl_leafVertices [Fintype V] [DecidableEq V]
    (ht : T.IsTree) (sub : T ≤ G) (h3 : 3 ≤ Fintype.card V) :
    G.IsConnectedDominating (↑(T.leafVerticesᶜ) : Set V) := by
  classical
  have eq : (↑(T.leafVerticesᶜ) : Set V) = {v | ¬ ∃! w, T.Adj v w} := by
    ext v; simp [mem_leafVertices]
  rw [eq]
  obtain ⟨hc, hd⟩ := internal_core ht sub h3
  refine ⟨fun v => ?_, hc⟩
  by_cases hv : v ∈ {x | ¬ ∃! w, T.Adj x w}
  · exact Or.inl hv
  · obtain ⟨w, hw, adj⟩ := hd v hv
    exact Or.inr ⟨w, hw, adj.symm⟩


/-- **Connected domination number plus maximum spanning-tree leaf count.** In a connected
finite simple graph with at least three vertices, these two numbers sum to the vertex
count. Leaves are vertices of degree one in the chosen tree, not in the ambient graph.

Source: Griggs, [§1, p. 2](https://arxiv.org/pdf/1905.13292v1#page=2), for the identity on
connected graphs of order at least three. -/
theorem Connected.connectedDominationNumber_add_maxSpanningTreeLeaves [Fintype V]
    (hg : G.Connected) (h3 : 3 ≤ Fintype.card V) :
    G.connectedDominationNumber + G.maxSpanningTreeLeaves = Fintype.card V := by
  classical
  obtain ⟨D, hd, hD⟩ := hg.exists_minimum_connectedDominating
  obtain ⟨T, sub, hT, outside⟩ := tree_of_dominating hD
  have cover := Finset.card_le_card outside
  have dsize := Finset.card_compl_add_card D
  have treeLe := leaves_le_max sub hT
  have maxLe : G.maxSpanningTreeLeaves ≤ Fintype.card V - G.connectedDominationNumber := by
    unfold maxSpanningTreeLeaves
    refine csSup_le ?_ ?_
    · exact ⟨T.leafVertices.card, T, sub, hT, rfl⟩
    rintro k ⟨U, usub, hu, rfl⟩
    have domLe := connDom_le (hu.isConnectedDominating_compl_leafVertices usub h3)
    have count := Finset.card_compl_add_card U.leafVertices
    omega
  omega

/-- **Minimum connected dominating sets prescribe the leaves of optimal trees.**
For a graph of order at least three, there is a spanning tree whose leaves
are exactly the vertices outside the given minimum set and whose leaf count is maximum.

Source: Griggs, [§1, p. 2](https://arxiv.org/pdf/1905.13292v1#page=2), for the construction
from a connected dominating set and the complementary optimization problems. The exact
correspondence for every minimum set is not stated there and is proved here. -/
theorem IsConnectedDominating.exists_max_leaf_tree [Fintype V] [DecidableEq V] {D : Finset V}
    (hD : G.IsConnectedDominating D) (hmin : D.card = G.connectedDominationNumber)
    (h3 : 3 ≤ Fintype.card V) : ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      T.leafVertices = Dᶜ ∧ T.leafVertices.card = G.maxSpanningTreeLeaves := by
  obtain ⟨T, sub, ht, outside⟩ := tree_of_dominating hD
  have total := (ht.connected.mono sub).connectedDominationNumber_add_maxSpanningTreeLeaves h3
  have count := Finset.card_compl_add_card D
  have lower := Finset.card_le_card outside
  have upper := leaves_le_max sub ht
  refine ⟨T, sub, ht, (Finset.eq_of_subset_of_card_le outside (by omega)).symm, by omega⟩

/-- **The nonleaves of an optimal tree minimize connected domination.**
The complement of the chosen tree’s leaves attains the connected
domination number of the ambient graph when the vertex count is at least three.

Source: Griggs, [§1, p. 2](https://arxiv.org/pdf/1905.13292v1#page=2), for the construction
from a spanning tree and the complementary optimization problems. The statement for every
optimal tree is not stated there and is proved here. -/
theorem IsTree.compl_leaves_minimum_connectedDominating [Fintype V] [DecidableEq V]
    (ht : T.IsTree) (sub : T ≤ G) (hmax : T.leafVertices.card = G.maxSpanningTreeLeaves)
    (h3 : 3 ≤ Fintype.card V) : G.IsConnectedDominating (↑(T.leafVerticesᶜ) : Set V) ∧
      (T.leafVerticesᶜ).card = G.connectedDominationNumber := by
  have total := (ht.connected.mono sub).connectedDominationNumber_add_maxSpanningTreeLeaves h3
  have count := Finset.card_compl_add_card T.leafVertices
  exact ⟨ht.isConnectedDominating_compl_leafVertices sub h3, by omega⟩

/-- **Complementary feasibility thresholds.** On a finite graph with at least three
vertices, a connected dominating set of size at most `k` exists exactly when a spanning
tree has at least `n - k` leaves. The witnesses are a vertex set and a tree on the original
vertex type; no encoding of decision problems is involved.

Source: Griggs, [§1, p. 2](https://arxiv.org/pdf/1905.13292v1#page=2), for the two witness
constructions; the threshold formulation follows here. -/
theorem exists_connectedDominating_iff_spanningTreeLeaves [Fintype V] (G : SimpleGraph V)
    (h3 : 3 ≤ Fintype.card V) (k : ℕ) :
    (∃ D : Finset V, G.IsConnectedDominating D ∧ D.card ≤ k) ↔
      ∃ T ≤ G, T.IsTree ∧ Fintype.card V - k ≤ T.leafVertices.card := by
  classical
  constructor
  · rintro ⟨D, hD, bound⟩
    obtain ⟨T, sub, ht, out⟩ := tree_of_dominating hD
    have large := Finset.card_le_card out
    have size := Finset.card_compl_add_card D
    exact ⟨T, sub, ht, by omega⟩
  · rintro ⟨T, sub, ht, bound⟩
    have size := Finset.card_compl_add_card T.leafVertices
    exact ⟨T.leafVerticesᶜ, ht.isConnectedDominating_compl_leafVertices sub h3, by omega⟩

end SimpleGraph
