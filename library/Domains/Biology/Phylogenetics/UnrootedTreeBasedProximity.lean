/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Quot
public import MathlibExt.Combinatorics.SimpleGraph.DegreeOneVertices
public import MathlibExt.Combinatorics.SimpleGraph.BlockGraph
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.Cyclomatic

/-!
# Proximity of unrooted phylogenetic networks to tree-based networks

An unrooted phylogenetic network is a finite connected simple graph whose vertices of degree one
(its leaves) are the taxa and whose other vertices have degree at least three (Fischer–Francis,
Section 2, p. 3). Here the taxon set `X` is the set of leaves itself, `leaves G`. The network is
tree-based when it has a support tree: a spanning tree whose leaves are exactly the leaves of the
network (Section 2, pp. 4–5).

Fischer and Francis measure how far a network is from being tree-based in four ways, all natural
numbers (Definition 3.1, p. 6):

* `spanningTreeLeafExcess` (`ℓ`): the least number of leaves of a spanning tree that are not
  leaves of the network;
* `leafAdditionDistance` (`t`): the least number of leaves that must be attached to edges of the
  network to make it tree-based (`attachLeaves`);
* `pathPartitionExcess` (`p`): `k + 1 - |X|`, for the least length `k` of a sequence of paths
  that partitions the vertices so that each path after the first has an endpoint adjacent to an
  earlier path (`IsOrderedPathPartition`);
* `minSupportTier` (`τ`): the least tier of a support network, a connected spanning subgraph whose
  leaves are exactly the leaves of the network; the `tier` of a graph is the least number of its
  edges whose removal leaves a tree.

## Main results

* `isTreeBased_iff_spanningTreeLeafExcess_eq_zero`: a connected graph on at least two vertices is
  tree-based exactly when `ℓ = 0`.
* `isTreeBased_iff_minSupportTier_eq_zero`: a connected graph is tree-based exactly when `τ = 0`.
* `spanningTreeLeafExcess_eq_minSupportTier`: `ℓ = τ` for every unrooted phylogenetic network
  with at least two leaves.
* `spanningTreeLeafExcess_le_pathPartitionExcess`: `ℓ ≤ p` for every connected graph on at least
  two vertices; hence `p = 0` forces tree-basedness
  (`isTreeBased_of_pathPartitionExcess_eq_zero`).
* `tier_eq_cyclomaticNumber`: on a connected graph the tier is the cyclomatic number.

These are parts of Theorem 3.2 of the source (p. 6), which states `ℓ = p = t = τ` for proper
networks with at least two leaves.

## Conventions

The source deletes an edge by removing it and then suppressing each end left with degree two
(Section 2, p. 4), and defines the tier through such deletions (Section 2, p. 4). Here `tier`
removes edges without suppressing vertices, which is the count the source's proof of Theorem 3.2
uses: adding one edge to a spanning tree raises the tier by one (p. 8). The tier the source gives
for the network of its Figure 2 (p. 4) is also the count without suppression.

Counts use `Set.ncard`, which is `0` on infinite sets; the results take `V` finite.

In `attachLeaves`, the leaves attached to one edge `e` are strung along it starting from the
endpoint `(Quot.out e).1`.

## Implementation notes

* `τ ≤ ℓ` (`minSupportTier_le_spanningTreeLeafExcess`) follows the source's proof (p. 8): to a
  spanning tree attaining `ℓ`, add at each of its leaves that is not a leaf of the network one
  edge of the network outside the tree; this gives a support network of tier at most `ℓ`.
* `ℓ ≤ τ` (`spanningTreeLeafExcess_le_minSupportTier`) does not go through `t` as the source does:
  `exists_isTree_le_ncard_leaves_sdiff_le` removes, while a cycle remains, an edge of a cycle at
  a vertex with at least three neighbours, which creates at most one new leaf and lowers the tier
  by one.
* `ℓ ≤ p` (`spanningTreeLeafExcess_le_pathPartitionExcess`) follows the source's construction
  (pp. 6–7): the edges along the paths of an ordered path partition of length `k`, together with
  one edge from an endpoint of each later path to an earlier path, form a spanning tree with at
  most `k + 1` leaves (`exists_isTree_le_ncard_leaves_le`). An ordered path partition exists
  because the vertices, each as a one-vertex path, can be listed so that each is adjacent to an
  earlier one (`exists_isOrderedPathPartition`).

## References

* [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for unrooted
  phylogenetic networks* (Section 2, Definition 3.1 and Theorem 3.2)][fischer2020treebasedProximity]
-/

@[expose] public section

open SimpleGraph

namespace Domains.Biology.Phylogenetics.UnrootedNetwork

variable {V : Type*}

/-! ### Networks, proper networks and support trees -/

/-- The leaves of a graph $G$: its vertices with exactly one neighbour (degree one). For an
unrooted phylogenetic network these are the taxa.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Section 2, p. 3)][fischer2020treebasedProximity]. -/
abbrev leaves (G : SimpleGraph V) : Set V := G.degreeOneVertices

/-- $G$ is an **unrooted phylogenetic network** on its leaf set: a connected simple graph on $V$ in
which every vertex that is not a leaf (a vertex with exactly one neighbour) has at least three
neighbours. The taxon set $X$ is identified with the set of leaves of $G$.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Section 2, p. 3)][fischer2020treebasedProximity]. -/
structure IsNetwork (G : SimpleGraph V) : Prop where
  /-- The network is connected. -/
  connected : G.Connected
  /-- Every vertex that is not a leaf has at least three neighbours. -/
  three_le_ncard : ∀ v, v ∉ leaves G → 3 ≤ (G.neighborSet v).ncard

/-- An unrooted phylogenetic network $G$ is **proper** if every connected component left after
removing a cut edge of $G$ (an edge whose removal disconnects its ends), or after removing a cut
vertex of $G$ (a vertex whose removal separates two other vertices that were joined), contains a
leaf of $G$.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Section 2, pp. 3–4)][fischer2020treebasedProximity]. -/
structure IsProper (G : SimpleGraph V) : Prop where
  /-- Each component left after removing a cut edge contains a leaf. -/
  bridge : ∀ e, G.IsBridge e → ∀ c : (G.deleteEdges {e}).ConnectedComponent,
    ∃ x ∈ leaves G, (G.deleteEdges {e}).connectedComponentMk x = c
  /-- Each component left after removing a cut vertex contains a leaf. -/
  cutVertex : ∀ v, G.IsCutVertex v → ∀ c : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
      ∃ x : ({v}ᶜ : Set V), (x : V) ∈ leaves G ∧
        (G.induce ({v}ᶜ : Set V)).connectedComponentMk x = c

/-- $T$ is a **support tree** of $G$: a spanning tree of $G$ (a subgraph on all of $V$ that is a
tree) whose leaves are exactly the leaves of $G$.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Section 2, p. 4)][fischer2020treebasedProximity]. -/
def IsSupportTree (G T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree ∧ leaves T = leaves G

/-- $G$ is **tree-based** if it has a support tree: a spanning tree whose leaves are exactly the
leaves of $G$.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Section 2, pp. 4–5)][fischer2020treebasedProximity]. -/
def IsTreeBased (G : SimpleGraph V) : Prop :=
  ∃ T, IsSupportTree G T

/-- $H$ is a **support network** of $G$: a connected subgraph of $G$ on all of $V$ whose leaves
are exactly the leaves of $G$.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Section 2, p. 5)][fischer2020treebasedProximity]. -/
def IsSupportNetwork (G H : SimpleGraph V) : Prop :=
  H ≤ G ∧ H.Connected ∧ leaves H = leaves G

/-! ### The four measures -/

/-- The **tier** of a graph $H$ on a finite vertex type $V$: the least number of edges whose
removal from $H$ leaves a tree on $V$, that is, the least size of $E(H) \setminus E(T)$ over
spanning trees $T \le H$. Edges are removed without suppressing any vertex. The tier is $0$ when
$H$ has no spanning tree.

Source: introduced here, for the tier of [M. Fischer and A. Francis, *How tree-based is my
network? Proximity measures for unrooted phylogenetic networks* (Section 2,
p. 4)][fischer2020treebasedProximity], which the source defines through deletions that also
suppress ends left with degree two; the tier its Figure 2 gives (p. 4) and the count in its proof
of Theorem 3.2 (p. 8) are plain removals, as here. -/
noncomputable def tier (H : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T ≤ H, T.IsTree ∧ (H.edgeSet \ T.edgeSet).ncard = k}

/-- **$\ell$**: the least number of leaves of a spanning tree of $G$ that are not leaves of $G$,
over all trees $T \le G$ on $V$. It is $0$ when $G$ has no spanning tree.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Definition 3.1(1), p. 6)][fischer2020treebasedProximity]. -/
noncomputable def spanningTreeLeafExcess (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T ≤ G, T.IsTree ∧ (leaves T \ leaves G).ncard = k}

/-- The graph obtained from $G$ by attaching one new leaf to an edge for each entry of a list of
edges of $G$. Each entry gives a new subdivision vertex and a new leaf adjacent to it. Each edge
$e$ of $G$ that occurs in the list is removed and replaced by a path through the subdivision
vertices of the entries equal to $e$, in increasing order of position, from one endpoint of $e$
(chosen once for each edge) to the other. Every other edge of $G$ is kept. Entries that are not
edges of $G$ give no meaningful attachment.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Section 2, p. 5)][fischer2020treebasedProximity]. -/
def attachLeaves (G : SimpleGraph V) (es : List (Sym2 V)) :
    SimpleGraph (V ⊕ (Fin es.length × Bool)) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | .inl u, .inl v => G.Adj u v ∧ s(u, v) ∉ es
    | .inl u, .inr (j, false) =>
        (u = (Quot.out es[j]).1 ∧ ∀ i : Fin es.length, es[i] = es[j] → j ≤ i) ∨
          (u = (Quot.out es[j]).2 ∧ ∀ i : Fin es.length, es[i] = es[j] → i ≤ j)
    | .inr (j, false), .inr (i, true) => i = j
    | .inr (j, false), .inr (j', false) =>
        j < j' ∧ es[j] = es[j'] ∧ ∀ i : Fin es.length, j < i → i < j' → es[i] ≠ es[j]
    | _, _ => False

/-- **$t$**: the least number of leaves that can be attached to edges of $G$, several to one edge
allowed, so that the resulting graph is tree-based (it has a spanning tree whose leaves are exactly
its leaves, its vertices with exactly one neighbour). It is $0$ when no list of edges makes the
result tree-based.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Definition 3.1(2), p. 6)][fischer2020treebasedProximity]. -/
noncomputable def leafAdditionDistance (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ es : List (Sym2 V), (∀ e ∈ es, e ∈ G.edgeSet) ∧ es.length = k ∧
    IsTreeBased (attachLeaves G es)}

/-- An **ordered path partition** of $G$: a list of paths of $G$, each nonempty (a list of
distinct vertices, consecutive ones adjacent), such that every vertex lies in exactly one of them
and each path after the first has an endpoint (its first or last vertex) adjacent in $G$ to a
vertex of an earlier path.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Section 2, p. 6 and
Definition 3.1(3))][fischer2020treebasedProximity]. -/
def IsOrderedPathPartition (G : SimpleGraph V) (ps : List (List V)) : Prop :=
  (∀ π ∈ ps, π ≠ [] ∧ π.Nodup ∧ π.IsChain G.Adj) ∧ ps.flatten.Nodup ∧ (∀ v, v ∈ ps.flatten) ∧
    ∀ (i : ℕ) (hi : i < ps.length), 0 < i →
      ∃ a, (a ∈ ps[i].head? ∨ a ∈ ps[i].getLast?) ∧ ∃ b ∈ (ps.take i).flatten, G.Adj a b

/-- **$p$**: $k + 1 - |X|$, where $k$ is the least length of an ordered path partition of $G$ (a
list of nonempty paths in which every vertex lies exactly once and each path after the first has an
endpoint adjacent to a vertex of an earlier path) and $|X|$ is the number of leaves of $G$; the
subtraction is truncated at $0$, and $k$ is $0$ when $G$ has no ordered path partition.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Definition 3.1(3), p. 6)][fischer2020treebasedProximity]. -/
noncomputable def pathPartitionExcess (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ ps, IsOrderedPathPartition G ps ∧ ps.length = k} + 1 - (leaves G).ncard

/-- **$\tau$**: the least tier of a support network of $G$ (a connected subgraph on all of its
vertices whose leaves are exactly the leaves of $G$), that is, the least $k$ such that $G$ is
tier-$k$-based; the tier of a graph is the least number of its edges whose removal, without
suppressing any vertex, leaves a spanning tree. It is $0$ when $G$ has no support network.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Section 2, p. 5 and Definition 3.1(4),
p. 6)][fischer2020treebasedProximity], with the tier counted by plain removals as in its Figure 2
(p. 4) and in its proof of Theorem 3.2 (p. 8); its definition of the tier (p. 4) also suppresses
ends left with degree two. -/
noncomputable def minSupportTier (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ H, IsSupportNetwork G H ∧ tier H = k}

/-! ### Leaves of spanning subgraphs -/

/-- In a preconnected graph on a finite vertex type with at least two vertices, every vertex has
a neighbour (Mathlib's `SimpleGraph.Preconnected.degree_pos_of_nontrivial`, for `Set.ncard`). -/
private theorem ncard_neighborSet_pos [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Preconnected) (v : V) : 0 < (G.neighborSet v).ncard := by
  classical
  have := Fintype.ofFinite V
  exact (Set.ncard_pos (Set.toFinite _)).mpr
    (degree_pos_iff_nonempty.mp (hG.degree_pos_of_nontrivial v))

/-- Every leaf (vertex with exactly one neighbour) of a graph $G$ on a finite vertex type with at
least two vertices is a leaf of each preconnected subgraph $T \le G$ on all of $V$.

Source: derived here. -/
theorem leaves_subset_leaves_of_le [Finite V] [Nontrivial V] {G T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.Preconnected) : leaves G ⊆ leaves T := by
  intro x hx
  have hx1 : (G.neighborSet x).ncard = 1 := hx
  have h1 : (T.neighborSet x).ncard ≤ 1 :=
    hx1 ▸ Set.ncard_le_ncard (fun y hy => hTG hy)
  exact le_antisymm h1 (ncard_neighborSet_pos hT x)

/-! ### The tier of a connected graph -/

/-- The tier of a connected graph $H$ on a finite vertex type, the least number of its edges whose
removal, without suppressing any vertex, leaves a spanning tree, is its number of edges minus
$|V| - 1$: $\operatorname{tier}(H) + |V| = |E(H)| + 1$.

Source: derived here. -/
theorem tier_add_card_eq [Finite V] {H : SimpleGraph V} (hH : H.Connected) :
    tier H + Nat.card V = H.edgeSet.ncard + 1 := by
  have key : ∀ T ≤ H, T.IsTree →
      (H.edgeSet \ T.edgeSet).ncard + Nat.card V = H.edgeSet.ncard + 1 := by
    intro T hTH hT
    have hsub : T.edgeSet ⊆ H.edgeSet := edgeSet_mono hTH
    have h1 := Set.ncard_sdiff_add_ncard_of_subset hsub
    have h2 := hT.ncard_edgeSet_add_one
    omega
  obtain ⟨T, hTH, hT⟩ := hH.exists_isTree_le
  have hmem : (H.edgeSet \ T.edgeSet).ncard ∈
      {k | ∃ T ≤ H, T.IsTree ∧ (H.edgeSet \ T.edgeSet).ncard = k} := ⟨T, hTH, hT, rfl⟩
  obtain ⟨T', hT'H, hT', hk⟩ := Nat.sInf_mem ⟨_, hmem⟩
  rw [tier, ← hk]
  exact key T' hT'H hT'

/-- A connected graph on a finite vertex type is a tree exactly when its tier, the least number of
its edges whose removal, without suppressing any vertex, leaves a spanning tree, is $0$.

Source: derived here. -/
theorem tier_eq_zero_iff [Finite V] {H : SimpleGraph V} (hH : H.Connected) :
    tier H = 0 ↔ H.IsTree := by
  have h := tier_add_card_eq hH
  rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq]
  constructor
  · intro h0
    exact ⟨hH, by omega⟩
  · rintro ⟨-, h1⟩
    omega

/-- On a finite vertex type, the tier of a connected graph, the least number of its edges whose
removal, without suppressing any vertex, leaves a spanning tree, equals its cyclomatic number
$|E| + 1 - |V|$.

Source: derived here. -/
theorem tier_eq_cyclomaticNumber [Fintype V] {H : SimpleGraph V} [Fintype H.edgeSet]
    (hH : H.Connected) : tier H = StatMech.Lattice.cyclomaticNumber H := by
  have h := tier_add_card_eq hH
  rw [StatMech.Lattice.cyclomaticNumber, Nat.card_eq_fintype_card,
    Set.ncard_eq_toFinset_card' H.edgeSet] at *
  rw [edgeFinset]
  omega

/-! ### Tree-basedness and the measures `ℓ` and `τ` -/

/-- A connected graph $G$ on a finite vertex type with at least two vertices is tree-based (it has
a spanning tree whose leaves are exactly its leaves, its vertices with exactly one neighbour)
exactly when $\ell = 0$, where $\ell$ is the least number of leaves of a spanning tree of $G$ that
are not leaves of $G$.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Theorem 3.2, p. 6)][fischer2020treebasedProximity], stated there
for proper unrooted phylogenetic networks with at least two leaves; the general form is derived
here. -/
theorem isTreeBased_iff_spanningTreeLeafExcess_eq_zero [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) : IsTreeBased G ↔ spanningTreeLeafExcess G = 0 := by
  constructor
  · rintro ⟨T, hTG, hT, hl⟩
    refine Nat.sInf_eq_zero.mpr (Or.inl ⟨T, hTG, hT, ?_⟩)
    simp [hl]
  · intro h
    rcases Nat.sInf_eq_zero.mp h with ⟨T, hTG, hT, hk⟩ | hempty
    · refine ⟨T, hTG, hT, Set.Subset.antisymm ?_ (leaves_subset_leaves_of_le hTG
        hT.connected.preconnected)⟩
      exact Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp hk)
    · obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
      have hmem : (leaves T \ leaves G).ncard ∈
          {k | ∃ T ≤ G, T.IsTree ∧ (leaves T \ leaves G).ncard = k} := ⟨T, hTG, hT, rfl⟩
      rw [hempty] at hmem
      exact hmem.elim

/-- A connected graph $G$ on a finite vertex type is tree-based (it has a spanning tree whose
leaves are exactly its leaves, its vertices with exactly one neighbour) exactly when $\tau = 0$,
where $\tau$ is the least tier of a support network of $G$ (a connected subgraph on all of its
vertices whose leaves are exactly the leaves of $G$), the tier of a graph being the least number of
its edges whose removal, without suppressing any vertex, leaves a spanning tree.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Theorem 3.2, p. 6)][fischer2020treebasedProximity], stated there
for proper unrooted phylogenetic networks with at least two leaves; the general form is derived
here. -/
theorem isTreeBased_iff_minSupportTier_eq_zero [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    IsTreeBased G ↔ minSupportTier G = 0 := by
  constructor
  · rintro ⟨T, hTG, hT, hl⟩
    exact Nat.sInf_eq_zero.mpr (Or.inl ⟨T, ⟨hTG, hT.connected, hl⟩,
      (tier_eq_zero_iff hT.connected).mpr hT⟩)
  · intro h
    rcases Nat.sInf_eq_zero.mp h with ⟨H, ⟨hHG, hH, hl⟩, hk⟩ | hempty
    · exact ⟨H, hHG, (tier_eq_zero_iff hH).mp hk, hl⟩
    · have hmem : tier G ∈ {k | ∃ H, IsSupportNetwork G H ∧ tier H = k} :=
        ⟨G, ⟨le_rfl, hG, rfl⟩, rfl⟩
      rw [hempty] at hmem
      exact hmem.elim

/-- $\tau \le \ell$ for every unrooted phylogenetic network $G$ on a finite vertex type, where
$\ell$ is the least number of leaves of a spanning tree of $G$ that are not leaves of $G$ (its
vertices with exactly one neighbour), and $\tau$ is the least tier of a support network of $G$ (a
connected subgraph on all of its vertices whose leaves are exactly the leaves of $G$), the tier of
a graph being the least number of its edges whose removal, without suppressing any vertex, leaves a
spanning tree.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Theorem 3.2 and its proof,
pp. 6–8)][fischer2020treebasedProximity], stated there for proper unrooted phylogenetic networks
with at least two leaves; the general form is derived here. -/
theorem minSupportTier_le_spanningTreeLeafExcess [Finite V] {G : SimpleGraph V}
    (hG : IsNetwork G) : minSupportTier G ≤ spanningTreeLeafExcess G := by
  classical
  have : Nontrivial V := by
    obtain ⟨v⟩ := hG.connected.nonempty
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    have hempty : G.neighborSet v = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw => (G.ne_of_adj hw) (Subsingleton.elim v w)
    have h3 := hG.three_le_ncard v (by
      change ¬ (G.neighborSet v).ncard = 1
      rw [hempty, Set.ncard_empty]
      omega)
    rw [hempty, Set.ncard_empty] at h3
    omega
  obtain ⟨T₀, hT₀G, hT₀⟩ := hG.connected.exists_isTree_le
  have hne : {k | ∃ T ≤ G, T.IsTree ∧ (leaves T \ leaves G).ncard = k}.Nonempty :=
    ⟨_, T₀, hT₀G, hT₀, rfl⟩
  obtain ⟨T, hTG, hT, hk⟩ := Nat.sInf_mem hne
  set D := leaves T \ leaves G with hD
  -- each extra leaf of `T` has a network edge outside `T`
  have hext : ∀ v ∈ D, ∃ w, G.Adj v w ∧ ¬ T.Adj v w := by
    intro v hv
    by_contra! hcon
    have hsub : G.neighborSet v ⊆ T.neighborSet v := fun w hw => hcon w hw
    have h3 := hG.three_le_ncard v hv.2
    have h1 : (T.neighborSet v).ncard = 1 := hv.1
    have := Set.ncard_le_ncard hsub
    omega
  choose! f hfG hfT using hext
  set S : Set (Sym2 V) := (fun v => s(v, f v)) '' D with hS
  set H : SimpleGraph V := T ⊔ fromEdgeSet S with hH
  have hTH : T ≤ H := le_sup_left
  have hHG : H ≤ G := by
    refine sup_le hTG ?_
    intro a b hab
    rw [fromEdgeSet_adj] at hab
    obtain ⟨⟨v, hv, hve⟩, -⟩ := hab
    rcases Sym2.eq_iff.mp hve with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact hfG v hv
    · rw [← h1, ← h2]
      exact (hfG v hv).symm
  have hHc : H.Connected := hT.connected.mono hTH
  have hleaves : leaves H = leaves G := by
    refine Set.Subset.antisymm ?_ (leaves_subset_leaves_of_le hHG hHc.preconnected)
    intro x hx
    by_contra hxG
    have h2 : 2 ≤ (H.neighborSet x).ncard := by
      by_cases hxD : x ∈ D
      · obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp
          (ncard_neighborSet_pos hT.connected.preconnected x)
        have hyf : y ≠ f x := fun h => hfT x hxD (h ▸ hy)
        have hfx : H.Adj x (f x) := Or.inr ((fromEdgeSet_adj _).mpr
          ⟨⟨x, hxD, rfl⟩, (hfG x hxD).ne⟩)
        have hpair : ({y, f x} : Set V) ⊆ H.neighborSet x := by
          intro z hz
          rcases hz with rfl | rfl
          · exact hTH hy
          · exact hfx
        have := Set.ncard_le_ncard hpair
        rwa [Set.ncard_pair hyf] at this
      · have hxT : x ∉ leaves T := fun h => hxD ⟨h, hxG⟩
        have hpos := ncard_neighborSet_pos hT.connected.preconnected x
        have hTx : (T.neighborSet x).ncard ≠ 1 := hxT
        have hsubTH : T.neighborSet x ⊆ H.neighborSet x := fun y hy => hTH hy
        have := Set.ncard_le_ncard hsubTH
        omega
    have : (H.neighborSet x).ncard = 1 := hx
    omega
  have htier : tier H ≤ spanningTreeLeafExcess G := by
    have hsub : H.edgeSet \ T.edgeSet ⊆ S := by
      intro e he
      rw [hH, edgeSet_sup, edgeSet_fromEdgeSet] at he
      obtain ⟨he1, hnT⟩ := he
      rcases he1 with h | h
      · exact absurd h hnT
      · exact h.1
    calc tier H ≤ (H.edgeSet \ T.edgeSet).ncard := Nat.sInf_le ⟨T, hTH, hT, rfl⟩
      _ ≤ S.ncard := Set.ncard_le_ncard hsub
      _ ≤ D.ncard := Set.ncard_image_le
      _ = spanningTreeLeafExcess G := hk
  have hτ : minSupportTier G ≤ tier H := Nat.sInf_le ⟨H, ⟨hHG, hHc, hleaves⟩, rfl⟩
  exact hτ.trans htier

/-- The form of `exists_isTree_le_ncard_leaves_sdiff_le` with the tier written as
$|E(H)| + 1 - |V|$, proved by induction on it. -/
private theorem exists_isTree_le_ncard_leaves_sdiff_le_aux [Finite V] :
    ∀ (n : ℕ) (H : SimpleGraph V), H.Connected → (leaves H).Nonempty →
      H.edgeSet.ncard + 1 = Nat.card V + n →
        ∃ T ≤ H, T.IsTree ∧ (leaves T \ leaves H).ncard ≤ n := by
  intro n
  induction n with
  | zero =>
    intro H hH _ hcard
    refine ⟨H, le_rfl, ?_, by simp⟩
    rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq]
    exact ⟨hH, by omega⟩
  | succ n ih =>
    intro H hH hleaf hcard
    -- `H` has a cycle
    have hcyc : ¬ H.IsAcyclic := by
      intro hac
      have := (isTree_iff_connected_and_card.mp ⟨hH, hac⟩).2
      rw [Nat.card_coe_set_eq] at this
      omega
    simp only [IsAcyclic, not_forall, not_not] at hcyc
    obtain ⟨u, p, hp⟩ := hcyc
    have hsubN : ∀ x, p.toSubgraph.neighborSet x ⊆ H.neighborSet x :=
      fun x y hy => hy.adj_sub
    have htwo : ∀ x ∈ p.support, 2 ≤ (H.neighborSet x).ncard := fun x hx =>
      (hp.ncard_neighborSet_toSubgraph_eq_two hx) ▸ Set.ncard_le_ncard (hsubN x)
    -- some vertex of the cycle has a neighbour off the cycle
    have hbig : ∃ x ∈ p.support, (H.neighborSet x).ncard ≠ 2 := by
      by_contra! hall
      have hclosed : ∀ x ∈ p.support, ∀ y, H.Adj x y → y ∈ p.support := by
        intro x hx y hxy
        have heq : p.toSubgraph.neighborSet x = H.neighborSet x :=
          Set.eq_of_subset_of_ncard_le (hsubN x)
            (by rw [hall x hx, hp.ncard_neighborSet_toSubgraph_eq_two hx])
        have hy : y ∈ p.toSubgraph.neighborSet x := heq ▸ hxy
        exact (p.mem_verts_toSubgraph).mp (p.toSubgraph.edge_vert hy.symm)
      have hall' : ∀ y, y ∈ p.support := by
        intro y
        obtain ⟨q⟩ := hH.preconnected u y
        suffices ∀ a b (q : H.Walk a b), a ∈ p.support → b ∈ p.support from
          this u y q p.start_mem_support
        intro a b q
        induction q with
        | nil => exact id
        | cons hadj _ ihq => exact fun ha => ihq (hclosed _ ha _ hadj)
      obtain ⟨z, hz⟩ := hleaf
      have : (H.neighborSet z).ncard = 1 := hz
      have := hall z (hall' z)
      omega
    obtain ⟨x, hx, hx2⟩ := hbig
    have hx3 : 3 ≤ (H.neighborSet x).ncard := by
      have := htwo x hx
      omega
    obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp
      (by rw [hp.ncard_neighborSet_toSubgraph_eq_two hx]; omega :
        0 < (p.toSubgraph.neighborSet x).ncard)
    have hyp : y ∈ p.support := (p.mem_verts_toSubgraph).mp (p.toSubgraph.edge_vert hy.symm)
    have hxy : H.Adj x y := hy.adj_sub
    have hedge : s(x, y) ∈ p.edges := (p.mem_edges_toSubgraph).mp hy
    have hnb : ¬ H.IsBridge s(x, y) := fun hb => hb.notMem_edges_of_isCycle hp hedge
    set H' := H.deleteEdges {s(x, y)} with hH'
    have hH'c : H'.Connected := hH.preconnected.connected_deleteEdges_of_not_isBridge hnb
    have hH'card : H'.edgeSet.ncard + 1 = Nat.card V + n := by
      have h1 := Set.ncard_sdiff_singleton_add_one (s := H.edgeSet) (a := s(x, y))
        ((mem_edgeSet H).mpr hxy)
      rw [hH', edgeSet_deleteEdges]
      omega
    -- neighbourhoods away from `x` and `y` do not change
    have hsame : ∀ z, z ≠ x → z ≠ y → H'.neighborSet z = H.neighborSet z := by
      intro z hzx hzy
      ext w
      simp only [mem_neighborSet, hH', deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
      intro _ hzw
      rcases Sym2.eq_iff.mp hzw with ⟨h, -⟩ | ⟨h, -⟩
      · exact hzx h
      · exact hzy h
    have hleafH : ∀ z ∈ leaves H, z ≠ x ∧ z ≠ y := by
      intro z hz
      have h1 : (H.neighborSet z).ncard = 1 := hz
      refine ⟨fun h => ?_, fun h => ?_⟩
      · subst h
        omega
      · subst h
        have := htwo _ hyp
        omega
    have hsub1 : leaves H ⊆ leaves H' := by
      intro z hz
      obtain ⟨hzx, hzy⟩ := hleafH z hz
      change (H'.neighborSet z).ncard = 1
      rw [hsame z hzx hzy]
      exact hz
    have hsub2 : leaves H' ⊆ leaves H ∪ {y} := by
      intro z hz
      by_cases hzy : z = y
      · exact Or.inr hzy
      by_cases hzx : z = x
      · exfalso
        subst hzx
        have hset : H'.neighborSet z = H.neighborSet z \ {y} := by
          ext w
          simp only [mem_neighborSet, hH', deleteEdges_adj, Set.mem_singleton_iff, Set.mem_sdiff]
          constructor
          · rintro ⟨hw, hne⟩
            exact ⟨hw, fun h => hne (h ▸ rfl)⟩
          · rintro ⟨hw, hne⟩
            refine ⟨hw, fun h => hne ?_⟩
            rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨-, h2⟩
            · exact h
            · exact absurd h2.symm hw.ne
        have h1 : (H'.neighborSet z).ncard = 1 := hz
        have h2 := Set.ncard_sdiff_singleton_add_one (s := H.neighborSet z) (a := y) hxy
        rw [hset] at h1
        omega
      · left
        change (H.neighborSet z).ncard = 1
        rw [← hsame z hzx hzy]
        exact hz
    obtain ⟨T, hTH', hT, hTn⟩ := ih H' hH'c (hleaf.mono hsub1) hH'card
    refine ⟨T, hTH'.trans (deleteEdges_le _), hT, ?_⟩
    have hsub3 : leaves T \ leaves H ⊆ (leaves T \ leaves H') ∪ {y} := by
      rintro z ⟨hzT, hzH⟩
      by_cases hz' : z ∈ leaves H'
      · rcases hsub2 hz' with h | h
        · exact absurd h hzH
        · exact Or.inr h
      · exact Or.inl ⟨hzT, hz'⟩
    calc (leaves T \ leaves H).ncard ≤ ((leaves T \ leaves H') ∪ {y}).ncard :=
          Set.ncard_le_ncard hsub3
      _ ≤ (leaves T \ leaves H').ncard + ({y} : Set V).ncard := Set.ncard_union_le _ _
      _ ≤ n + 1 := by rw [Set.ncard_singleton]; omega

/-- A connected graph $H$ on a finite vertex type with at least one leaf (a vertex with exactly one
neighbour) has a spanning tree $T$ with at most $\operatorname{tier}(H)$ leaves that are not leaves
of $H$, where $\operatorname{tier}(H)$ is the least number of edges of $H$ whose removal, without
suppressing any vertex, leaves a spanning tree.

Source: derived here. -/
theorem exists_isTree_le_ncard_leaves_sdiff_le [Finite V] {H : SimpleGraph V} (hH : H.Connected)
    (hX : (leaves H).Nonempty) : ∃ T ≤ H, T.IsTree ∧ (leaves T \ leaves H).ncard ≤ tier H :=
  exists_isTree_le_ncard_leaves_sdiff_le_aux (tier H) H hH hX (by
    have := tier_add_card_eq hH
    omega)

/-- $\ell \le \tau$ for every connected graph $G$ on a finite vertex type with at least one leaf,
where $\ell$ is the least number of leaves of a spanning tree of $G$ that are not leaves of $G$
(its vertices with exactly one neighbour), and $\tau$ is the least tier of a support network of $G$
(a connected subgraph on all of its vertices whose leaves are exactly the leaves of $G$), the tier
of a graph being the least number of its edges whose removal, without suppressing any vertex,
leaves a spanning tree.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Theorem 3.2, p. 6)][fischer2020treebasedProximity], stated there
for proper unrooted phylogenetic networks with at least two leaves; the general form is derived
here. -/
theorem spanningTreeLeafExcess_le_minSupportTier [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hX : (leaves G).Nonempty) :
    spanningTreeLeafExcess G ≤ minSupportTier G := by
  have hne : {k | ∃ H, IsSupportNetwork G H ∧ tier H = k}.Nonempty :=
    ⟨_, G, ⟨le_rfl, hG, rfl⟩, rfl⟩
  obtain ⟨H, ⟨hHG, hH, hl⟩, hk⟩ := Nat.sInf_mem hne
  obtain ⟨T, hTH, hT, hTn⟩ := exists_isTree_le_ncard_leaves_sdiff_le hH (hl ▸ hX)
  rw [hl] at hTn
  calc spanningTreeLeafExcess G ≤ (leaves T \ leaves G).ncard :=
        Nat.sInf_le ⟨T, hTH.trans hHG, hT, rfl⟩
    _ ≤ tier H := hTn
    _ = minSupportTier G := hk

/-- **$\ell = \tau$** for every unrooted phylogenetic network $G$ on a finite vertex type with at
least two leaves, where $\ell$ is the least number of leaves of a spanning tree of $G$ that are not
leaves of $G$ (its vertices with exactly one neighbour), and $\tau$ is the least tier of a support
network of $G$ (a connected subgraph on all of its vertices whose leaves are exactly the leaves of
$G$), the tier of a graph being the least number of its edges whose removal, without suppressing
any vertex, leaves a spanning tree.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Theorem 3.2, p. 6)][fischer2020treebasedProximity], stated there
for proper networks with at least two leaves and with the tier of its Section 2 (p. 4), whose
deletions also suppress ends left with degree two; here the tier counts plain removals, as in its
proof (p. 8), and the general form is derived here. -/
theorem spanningTreeLeafExcess_eq_minSupportTier [Finite V] {G : SimpleGraph V}
    (hG : IsNetwork G) (hX : 2 ≤ (leaves G).ncard) :
    spanningTreeLeafExcess G = minSupportTier G := by
  obtain ⟨a, b, -, -, hab⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp (by omega :
    1 < (leaves G).ncard)
  have : Nontrivial V := ⟨⟨a, b, hab⟩⟩
  exact le_antisymm (spanningTreeLeafExcess_le_minSupportTier hG.connected
    ((Set.ncard_pos (Set.toFinite _)).mp (by omega)))
    (minSupportTier_le_spanningTreeLeafExcess hG)

/-! ### Ordered path partitions and `ℓ ≤ p` -/

/-- A vertex with two distinct neighbours is not a leaf. -/
private theorem notMem_leaves_of_adj_of_adj [Finite V] {H : SimpleGraph V} {v a b : V}
    (hab : a ≠ b) (ha : H.Adj v a) (hb : H.Adj v b) : v ∉ leaves H := by
  intro hv
  have hsub : ({a, b} : Set V) ⊆ H.neighborSet v := by
    intro z hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  have h2 := Set.ncard_le_ncard hsub
  rw [Set.ncard_pair hab] at h2
  have h1 : (H.neighborSet v).ncard = 1 := hv
  omega

/-- Every connected graph on a finite vertex type has an ordered path partition: a list of nonempty
paths in which every vertex lies exactly once and each path after the first has an endpoint
adjacent to a vertex of an earlier path.

Source: derived here. -/
theorem exists_isOrderedPathPartition [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ ps, IsOrderedPathPartition G ps := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨r⟩ := hG.nonempty
  have : Nonempty V := ⟨r⟩
  have key : ∀ n, n + 1 ≤ Fintype.card V → ∃ l : List V, l.length = n + 1 ∧ l.Nodup ∧
      ∀ (i : ℕ) (hi : i < l.length), 0 < i → ∃ j, ∃ hj : j < i, G.Adj l[i] (l[j]'(by omega)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨[r], rfl, List.nodup_singleton r, fun i hi h0 => ?_⟩
      simp only [List.length_singleton] at hi
      omega
    | succ n ih =>
      intro hn
      obtain ⟨l, hlen, hnd, hl⟩ := ih (by omega)
      have hout : ∃ w, w ∉ l := by
        by_contra! h
        have huniv : l.toFinset = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr fun w => List.mem_toFinset.mpr (h w)
        have hc := List.toFinset_card_of_nodup hnd
        rw [huniv, Finset.card_univ] at hc
        omega
      obtain ⟨w, hw⟩ := hout
      have h0 : 0 < l.length := by omega
      obtain ⟨q⟩ := hG.preconnected l[0] w
      obtain ⟨d, -, hd1, hd2⟩ :=
        q.exists_boundary_dart {x | x ∈ l} (List.getElem_mem h0) hw
      obtain ⟨j, hj, hjd⟩ := List.mem_iff_getElem.mp hd1
      refine ⟨l ++ [d.snd], by simp [hlen], ?_, ?_⟩
      · exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
          rw [List.mem_singleton] at hb
          rintro rfl
          exact hd2 (hb ▸ ha)⟩
      · intro i hi hpos
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hil : i < l.length
        · obtain ⟨j', hj', hadj⟩ := hl i hil hpos
          refine ⟨j', hj', ?_⟩
          rw [List.getElem_append_left hil, List.getElem_append_left (by omega)]
          exact hadj
        · have hieq : i = l.length := by omega
          refine ⟨j, by omega, ?_⟩
          rw [List.getElem_append_left hj]
          have : (l ++ [d.snd])[i] = d.snd := by
            rw [List.getElem_append_right (by omega)]
            simp [hieq]
          rw [this, hjd]
          exact d.adj.symm
  obtain ⟨l, hlen, hnd, hl⟩ := key (Fintype.card V - 1) (by
    have := Fintype.card_pos (α := V)
    omega)
  have hall : ∀ v, v ∈ l := by
    intro v
    have huniv : l.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnd, hlen]
      have := Fintype.card_pos (α := V)
      omega
    exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)
  have hflat : (l.map fun v => [v]).flatten = l := List.flatMap_singleton' l
  refine ⟨l.map fun v => [v], ?_, ?_, ?_, ?_⟩
  · intro π hπ
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hπ
    exact ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v⟩
  · rw [hflat]
    exact hnd
  · intro v
    rw [hflat]
    exact hall v
  · intro i hi hpos
    simp only [List.length_map] at hi
    obtain ⟨j, hj, hadj⟩ := hl i hi hpos
    refine ⟨l[i], Or.inl (by simp), l[j]'(by omega), ?_, hadj⟩
    have htake : ((l.map fun v => [v]).take i).flatten = l.take i := by
      rw [← List.map_take]
      exact List.flatMap_singleton' _
    rw [htake]
    exact List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩

/-- The edges between consecutive vertices of a list. -/
private def consecEdges (π : List V) : List (Sym2 V) :=
  (List.finRange (π.length - 1)).map fun j =>
    s(π[j.1]'(by have := j.2; omega), π[j.1 + 1]'(by have := j.2; omega))

private theorem length_consecEdges (π : List V) : (consecEdges π).length = π.length - 1 := by
  simp [consecEdges]

private theorem mem_consecEdges {π : List V} {e : Sym2 V} :
    e ∈ consecEdges π ↔ ∃ j, ∃ h : j + 1 < π.length, e = s(π[j], π[j + 1]) := by
  simp only [consecEdges, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j.1, by have := j.2; omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, by omega⟩, rfl⟩

/-- A graph on a finite nonempty vertex type with an ordered path partition of length $k$ (a list
of $k$ nonempty paths in which every vertex lies exactly once and each path after the first has an
endpoint adjacent to a vertex of an earlier path) has a spanning tree with at most $k + 1$ leaves
(vertices with exactly one neighbour).

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (proof of Theorem 3.2, pp. 6–7)][fischer2020treebasedProximity],
where it is shown for proper unrooted phylogenetic networks; the general form is derived here. -/
theorem exists_isTree_le_ncard_leaves_le [Finite V] [Nonempty V] {G : SimpleGraph V}
    {ps : List (List V)} (hP : IsOrderedPathPartition G ps) :
    ∃ T ≤ G, T.IsTree ∧ (leaves T).ncard ≤ ps.length + 1 := by
  classical
  obtain ⟨hpath, hnd, hcov, hord⟩ := hP
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hab : ∀ i : ℕ, ∃ ab : V × V, ∀ (hi : i < ps.length), 0 < i →
      (ab.1 ∈ ps[i].head? ∨ ab.1 ∈ ps[i].getLast?) ∧ ab.2 ∈ (ps.take i).flatten ∧
        G.Adj ab.1 ab.2 := by
    intro i
    by_cases h : i < ps.length ∧ 0 < i
    · obtain ⟨a, ha, b, hb, hadj⟩ := hord i h.1 h.2
      exact ⟨(a, b), fun _ _ => ⟨ha, hb, hadj⟩⟩
    · exact ⟨(v₀, v₀), fun hi hpos => absurd ⟨hi, hpos⟩ h⟩
  choose ab hab using hab
  set A : List (Sym2 V) := ps.flatMap consecEdges with hA
  set B : List (Sym2 V) :=
    (List.range' 1 (ps.length - 1)).map fun i => s((ab i).1, (ab i).2) with hB
  set T : SimpleGraph V := fromEdgeSet {e | e ∈ A ∨ e ∈ B} with hT
  have hne0 : ∀ i (hi : i < ps.length), 0 < ps[i].length := fun i hi =>
    List.length_pos_of_ne_nil (hpath _ (List.getElem_mem hi)).1
  have hdisj : ∀ i j (hi : i < ps.length) (hj : j < ps.length), i ≠ j →
      ∀ v ∈ ps[i], v ∉ ps[j] := by
    intro i j hi hj hij v hvi hvj
    have hpw := (List.nodup_flatten.mp hnd).2
    rw [List.pairwise_iff_getElem] at hpw
    rcases lt_or_gt_of_ne hij with h | h
    · exact hpw i j hi hj h hvi hvj
    · exact hpw j i hj hi h hvj hvi
  have hindex : ∀ v, ∃ i, ∃ hi : i < ps.length, v ∈ ps[i] := by
    intro v
    obtain ⟨π, hπ, hv⟩ := List.mem_flatten.mp (hcov v)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hπ
    exact ⟨i, hi, hv⟩
  have hearlier : ∀ i (hi : i < ps.length) b, b ∈ (ps.take i).flatten →
      ∃ j, ∃ hj : j < i, b ∈ ps[j]'(by omega) := by
    intro i hi b hb
    obtain ⟨π, hπ, hbπ⟩ := List.mem_flatten.mp hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hπ
    simp only [List.length_take] at hj
    refine ⟨j, by omega, ?_⟩
    rwa [List.getElem_take] at hbπ
  have hTadjA : ∀ i (hi : i < ps.length) j (hj : j + 1 < ps[i].length),
      T.Adj ps[i][j] ps[i][j + 1] := by
    intro i hi j hj
    rw [hT, fromEdgeSet_adj]
    refine ⟨Or.inl (List.mem_flatMap.mpr ⟨ps[i], List.getElem_mem hi,
      mem_consecEdges.mpr ⟨j, hj, rfl⟩⟩), fun h => ?_⟩
    have := ((hpath _ (List.getElem_mem hi)).2.1.getElem_inj_iff).mp h
    omega
  have hTadjB : ∀ i (hi : i < ps.length), 0 < i → T.Adj (ab i).1 (ab i).2 := by
    intro i hi hpos
    rw [hT, fromEdgeSet_adj]
    exact ⟨Or.inr (List.mem_map.mpr ⟨i, List.mem_range'_1.mpr ⟨hpos, by omega⟩, rfl⟩),
      (hab i hi hpos).2.2.ne⟩
  have hTG : T ≤ G := by
    intro u v huv
    rw [hT, fromEdgeSet_adj] at huv
    obtain ⟨hA' | hB', -⟩ := huv
    · obtain ⟨π, hπ, he⟩ := List.mem_flatMap.mp hA'
      obtain ⟨j, hj, he⟩ := mem_consecEdges.mp he
      have hchain := List.isChain_iff_getElem.mp (hpath π hπ).2.2 j hj
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hchain
      · exact hchain.symm
    · obtain ⟨i, hi, he⟩ := List.mem_map.mp hB'
      rw [List.mem_range'_1] at hi
      have hadj := (hab i (by omega) (by omega)).2.2
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
        exact hadj
      · rw [← h1, ← h2]
        exact hadj.symm
  -- `T` is connected
  have hlen0 : 0 < ps.length := by
    obtain ⟨i, hi, -⟩ := hindex v₀
    omega
  have hreachPath : ∀ i (hi : i < ps.length) j (hj : j < ps[i].length),
      T.Reachable (ps[i][0]'(hne0 i hi)) ps[i][j] := by
    intro i hi j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; exact (ih (by omega)).trans (hTadjA i hi j hj).reachable
  have hreachIn : ∀ i (hi : i < ps.length) u v, u ∈ ps[i] → v ∈ ps[i] → T.Reachable u v := by
    intro i hi u v hu hv
    obtain ⟨ju, hju, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨jv, hjv, rfl⟩ := List.mem_iff_getElem.mp hv
    exact (hreachPath i hi ju hju).symm.trans (hreachPath i hi jv hjv)
  have hamem : ∀ i (hi : i < ps.length), 0 < i → (ab i).1 ∈ ps[i] := fun i hi hpos =>
    (hab i hi hpos).1.elim List.mem_of_mem_head? List.mem_of_mem_getLast?
  have hreach : ∀ i (hi : i < ps.length), ∀ v ∈ ps[i],
      T.Reachable (ps[0][0]'(hne0 0 hlen0)) v := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi v hv
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact hreachIn 0 hlen0 _ _ (List.getElem_mem _) hv
      · obtain ⟨j, hj, hbj⟩ := hearlier i hi _ (hab i hi hpos).2.1
        exact (ih j hj (by omega) _ hbj).trans ((hTadjB i hi hpos).symm.reachable.trans
          (hreachIn i hi _ _ (hamem i hi hpos) hv))
  have hTconn : T.Connected := ⟨fun u v => by
    obtain ⟨i, hi, hu⟩ := hindex u
    obtain ⟨j, hj, hv⟩ := hindex v
    exact (hreach i hi u hu).symm.trans (hreach j hj v hv)⟩
  -- `T` has at most `|V| - 1` edges, so it is a tree
  have hsumlen : ∀ qs : List (List V), (∀ π ∈ qs, π ≠ []) →
      (qs.map fun π => π.length - 1).sum + qs.length = qs.flatten.length := by
    intro qs
    induction qs with
    | nil => intro _; simp
    | cons π qs ih =>
      intro h
      have h1 := List.length_pos_of_ne_nil (h π (by simp))
      have h2 := ih (fun π' hπ' => h π' (by simp [hπ']))
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons,
        List.length_append]
      omega
  have hflatlen : ps.flatten.length = Nat.card V := by
    have := Fintype.ofFinite V
    have huniv : ps.flatten.toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun v => List.mem_toFinset.mpr (hcov v)
    rw [← List.toFinset_card_of_nodup hnd, huniv, Finset.card_univ, Nat.card_eq_fintype_card]
  have hAlen : A.length + ps.length = Nat.card V := by
    rw [hA, List.length_flatMap, ← hflatlen, ← hsumlen ps (fun π hπ => (hpath π hπ).1)]
    simp only [length_consecEdges]
  have hBlen : B.length = ps.length - 1 := by simp [hB]
  have hEle : T.edgeSet.ncard ≤ A.length + B.length := by
    have hsub : T.edgeSet ⊆ ↑(A ++ B).toFinset := by
      intro e he
      rw [hT, edgeSet_fromEdgeSet] at he
      rw [List.coe_toFinset]
      exact List.mem_append.mpr he.1
    calc T.edgeSet.ncard ≤ (↑(A ++ B).toFinset : Set (Sym2 V)).ncard :=
          Set.ncard_le_ncard hsub
      _ = (A ++ B).toFinset.card := Set.ncard_coe_finset _
      _ ≤ (A ++ B).length := List.toFinset_card_le _
      _ = A.length + B.length := List.length_append
  have hTtree : T.IsTree := by
    have h := tier_add_card_eq hTconn
    exact (tier_eq_zero_iff hTconn).mp (by omega)
  -- the leaves of `T` lie among the far endpoints of the paths
  set opp : ℕ → Option V := fun i =>
    if (ab i).1 ∈ (ps.getD i []).head? then (ps.getD i []).getLast? else (ps.getD i []).head?
    with hopp
  set C : List V := (ps.getD 0 []).head?.toList ++ (ps.getD 0 []).getLast?.toList ++
    (List.range' 1 (ps.length - 1)).filterMap opp with hC
  have hClen : C.length ≤ ps.length + 1 := by
    have h1 := List.length_filterMap_le opp (List.range' 1 (ps.length - 1))
    have h2 : ((ps.getD 0 []).head?.toList).length ≤ 1 := by
      cases (ps.getD 0 []).head? <;> simp
    have h3 : ((ps.getD 0 []).getLast?.toList).length ≤ 1 := by
      cases (ps.getD 0 []).getLast? <;> simp
    simp only [hC, List.length_append, List.length_range'] at h1 ⊢
    omega
  have hhead : ∀ i (hi : i < ps.length) a, a ∈ ps[i].head? ↔ ps[i][0]'(hne0 i hi) = a := by
    intro i hi a
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (hne0 i hi), Option.mem_def,
      Option.some_inj]
  have hlast : ∀ i (hi : i < ps.length) a, a ∈ ps[i].getLast? ↔
      ps[i][ps[i].length - 1]'(by have := hne0 i hi; omega) = a := by
    intro i hi a
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by have := hne0 i hi; omega),
      Option.mem_def, Option.some_inj]
  have hleafC : leaves T ⊆ ↑C.toFinset := by
    intro v hv
    rw [List.coe_toFinset]
    obtain ⟨i, hi, hvi⟩ := hindex v
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvi
    have hgetD : ps.getD i [] = ps[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hndi := (hpath _ (List.getElem_mem hi)).2.1
    by_cases hint : 0 < j ∧ j + 1 < ps[i].length
    · exfalso
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine notMem_leaves_of_adj_of_adj (a := ps[i][j']) (b := ps[i][j' + 1 + 1]) ?_
        (hTadjA i hi j' (by omega)).symm (hTadjA i hi (j' + 1) hint.2) hv
      intro h
      have := (hndi.getElem_inj_iff).mp h
      omega
    have hend : j = 0 ∨ j = ps[i].length - 1 := by omega
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · -- the first path contributes both endpoints
      have hgetD0 : ps.getD 0 [] = ps[0] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen0, Option.getD_some]
      simp only [hC, List.mem_append, Set.mem_ofPred_eq]
      left
      rcases hend with rfl | hjl
      · left
        rw [hgetD0, Option.mem_toList, ← Option.mem_def, hhead 0 hlen0]
      · right
        rw [hgetD0, Option.mem_toList, ← Option.mem_def, hlast 0 hlen0]
        simp only [hjl]
    · -- a later path contributes its endpoint opposite the attaching one
      simp only [hC, List.mem_append, Set.mem_ofPred_eq, List.mem_filterMap, List.mem_range'_1]
      right
      refine ⟨i, ⟨hpos, by omega⟩, ?_⟩
      have hb := (hab i hi hpos).2.1
      obtain ⟨j₀, hj₀, hbj₀⟩ := hearlier i hi _ hb
      have hbnot : (ab i).2 ∉ ps[i] := fun h =>
        hdisj j₀ i (by omega) hi (by omega) _ hbj₀ h
      have hlenge : ∀ k (hk : k < ps[i].length), ps[i][k] ≠ (ab i).2 := fun k hk h =>
        hbnot (h ▸ List.getElem_mem hk)
      simp only [hopp, hgetD]
      by_cases ha : (ab i).1 ∈ ps[i].head?
      · simp only [ha, ↓reduceIte]
        rw [← Option.mem_def, hlast i hi]
        rcases hend with rfl | hjl
        · by_cases hl1 : ps[i].length = 1
          · simp only [hl1]
          · exfalso
            have ha0 := (hhead i hi _).mp ha
            refine notMem_leaves_of_adj_of_adj (a := ps[i][1]'(by omega)) (b := (ab i).2)
              (hlenge 1 (by omega)) (hTadjA i hi 0 (by omega)) ?_ hv
            rw [ha0]
            exact hTadjB i hi hpos
        · simp only [hjl]
      · simp only [ha, ↓reduceIte]
        rw [← Option.mem_def, hhead i hi]
        rcases hend with rfl | hjl
        · rfl
        · by_cases hl1 : j = 0
          · simp only [hl1]
          · exfalso
            have hal := (hab i hi hpos).1.resolve_left ha
            rw [hlast i hi] at hal
            obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            refine notMem_leaves_of_adj_of_adj (a := ps[i][j']) (b := (ab i).2)
              (hlenge j' (by omega)) (hTadjA i hi j' (by omega)).symm ?_ hv
            have : ps[i][j' + 1] = (ab i).1 := by
              rw [← hal]
              simp only [hjl]
            rw [this]
            exact hTadjB i hi hpos
  refine ⟨T, hTG, hTtree, ?_⟩
  calc (leaves T).ncard ≤ (↑C.toFinset : Set V).ncard := Set.ncard_le_ncard hleafC
    _ = C.toFinset.card := Set.ncard_coe_finset _
    _ ≤ C.length := List.toFinset_card_le _
    _ ≤ ps.length + 1 := hClen

/-- $\ell \le p$ for every connected graph $G$ on a finite vertex type with at least two vertices,
where $\ell$ is the least number of leaves of a spanning tree of $G$ that are not leaves of $G$
(its vertices with exactly one neighbour), and $p = k + 1 - |X|$, with $k$ the least length of an
ordered path partition of $G$ (a list of nonempty paths in which every vertex lies exactly once and
each path after the first has an endpoint adjacent to a vertex of an earlier path), $|X|$ the
number of leaves of $G$, and the subtraction truncated at $0$.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Theorem 3.2 and its proof,
pp. 6–7)][fischer2020treebasedProximity], stated there for proper unrooted phylogenetic networks
with at least two leaves; the general form is derived here. -/
theorem spanningTreeLeafExcess_le_pathPartitionExcess [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    spanningTreeLeafExcess G ≤ pathPartitionExcess G := by
  obtain ⟨ps₀, hps₀⟩ := exists_isOrderedPathPartition hG
  have hne : {k | ∃ ps, IsOrderedPathPartition G ps ∧ ps.length = k}.Nonempty :=
    ⟨_, ps₀, hps₀, rfl⟩
  obtain ⟨ps, hps, hk⟩ := Nat.sInf_mem hne
  obtain ⟨T, hTG, hT, hleaf⟩ := exists_isTree_le_ncard_leaves_le hps
  have hsub := leaves_subset_leaves_of_le hTG hT.connected.preconnected
  have hdiff := Set.ncard_sdiff hsub
  calc spanningTreeLeafExcess G ≤ (leaves T \ leaves G).ncard := Nat.sInf_le ⟨T, hTG, hT, rfl⟩
    _ ≤ pathPartitionExcess G := by
      rw [hdiff, pathPartitionExcess, ← hk]
      omega

/-- A connected graph $G$ on a finite vertex type with at least two vertices is tree-based (it has
a spanning tree whose leaves are exactly its leaves, its vertices with exactly one neighbour) when
$p = 0$, where $p = k + 1 - |X|$, with $k$ the least length of an ordered path partition of $G$ (a
list of nonempty paths in which every vertex lies exactly once and each path after the first has an
endpoint adjacent to a vertex of an earlier path), $|X|$ the number of leaves of $G$, and the
subtraction truncated at $0$.

Source: [M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for
unrooted phylogenetic networks* (Theorem 3.2, p. 6)][fischer2020treebasedProximity], stated
there, as one direction of an equivalence, for proper unrooted phylogenetic networks with at
least two leaves; the general form is derived here. -/
theorem isTreeBased_of_pathPartitionExcess_eq_zero [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (hp : pathPartitionExcess G = 0) : IsTreeBased G :=
  (isTreeBased_iff_spanningTreeLeafExcess_eq_zero hG).mpr
    (Nat.le_zero.mp (hp ▸ spanningTreeLeafExcess_le_pathPartitionExcess hG))

end Domains.Biology.Phylogenetics.UnrootedNetwork
