/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Graph.Connected.EdgeCut
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import MathlibExt.Combinatorics.SimpleGraph.EdgeSubdivision
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Three notions of tree-basedness for unrooted nonbinary phylogenetic networks

An unrooted phylogenetic network on a finite non-empty set $X$ of leaves is a finite connected
graph without vertices of degree $2$ whose vertices of degree $1$ are exactly the elements of $X$
(`IsPhylogeneticNetwork`); a vertex may have degree $4$ or more. Hendriksen defines three
ways for such a network $N$ to be a tree with added edges, through the spanning trees $T$ of $N$
whose vertices of degree $1$ are exactly the elements of $X$:

* `LooselyTreeBased`: such a tree $T$ exists;
* `TreeBased`: such a tree $T$ contains every edge of $N$ between two vertices with degree at least
  $4$ in $N$, and every vertex of degree $2$ in $T$ has degree $3$ in $N$;
* `StrictlyTreeBased`: such a tree $T$ contains every edge of $N$ at a vertex of degree at least
  $4$ in $N$.

The three predicates are defined for every graph $N$ and every set $X$ of its vertices.
`blobNetwork` is the network $B_N$ of a blob $B$ of $N$: $B$ together with the cut edges of $N$
with an end in $B$.

## Main results

* `TreeBased.looselyTreeBased` and `StrictlyTreeBased.treeBased`: strictly tree-based implies
  tree-based when no vertex has degree $2$, and tree-based implies loosely tree-based.
* `treeBased_iff_exists_isSubdivision` and `strictlyTreeBased_iff_exists_isSubdivision`: the
  characterizations by subdividing the edges of a tree and adding edges.
* `looselyTreeBased_pair_iff_exists_isHamiltonian`: a finite graph is loosely tree-based on two
  distinct vertices exactly when it has a Hamiltonian path between them.
* `treeBased_iff_of_encard_le_three`: the three notions coincide when every degree is at most $3$
  and none is $2$.
* `exists_looselyTreeBased_and_not_treeBased`, `exists_treeBased_and_not_strictlyTreeBased` and
  `exists_not_looselyTreeBased`: the inclusions are strict, and a network with a vertex of degree
  at least $4$ need not be loosely tree-based.

## Implementation notes

Degrees are the cardinalities `Set.encard` of neighbour sets. The examples are concrete graphs on
`Fin 8` and `Fin 9`: a triangle of three vertices of degree $4$ with two leaves each
(loosely tree-based, not tree-based), a triangle of two vertices of degree $4$ with two leaves
each and one vertex of degree $3$ with one leaf (tree-based, not strictly tree-based), and a
network on two leaves in which three pairwise non-adjacent vertices of degree $3$ have all their
neighbours among three vertices (not loosely tree-based, by counting the edges of a spanning
tree). In the two characterizations by subdivision, the vertex type of the tree lies in the universe
of the network's vertex type.

## References

* [M. Hendriksen, *Tree-Based Unrooted Nonbinary Phylogenetic Networks*][hendriksen2017treebased]
-/

@[expose] public section

universe u

namespace Domains.Biology.Phylogenetics.UnrootedTreeBasedNetworks

open SimpleGraph

variable {V : Type*}

/-- **Unrooted phylogenetic network.** A graph $N$ on a vertex set $V$ is an unrooted
phylogenetic network on a set $X \subseteq V$ of leaves when $V$ is finite, $X$ is non-empty, $N$
is connected, no vertex of $N$ has degree $2$, and the vertices of degree $1$ are exactly the
elements of $X$. Here the degree of a vertex is the number of its neighbours, and the graph is
simple: its edges are unordered pairs of distinct vertices. A vertex may have degree $4$
or more.

Source: introduced here, for the phylogenetic networks of [M. Hendriksen, *Tree-Based Unrooted
Nonbinary Phylogenetic Networks* (Definition 2.1, p. 2)][hendriksen2017treebased], which are
defined there with a finite non-empty leaf set; the finiteness of the whole vertex set is part of
the definition here. Definition 2.1, as stated there and followed here, does not count the graph
with a single vertex as a network, although Remark 3.6 (p. 7) there speaks of that graph as a
network on one leaf. -/
structure IsPhylogeneticNetwork (N : SimpleGraph V) (X : Set V) : Prop where
  /-- The vertex set is finite. -/
  finite : Finite V
  /-- There is at least one leaf. -/
  nonempty : X.Nonempty
  /-- The graph is connected. -/
  connected : N.Connected
  /-- No vertex has degree `2`. -/
  encard_neighborSet_ne_two (v : V) : (N.neighborSet v).encard ≠ 2
  /-- The vertices of degree `1` are exactly the leaves. -/
  encard_neighborSet_eq_one_iff (v : V) : (N.neighborSet v).encard = 1 ↔ v ∈ X

/-- **Loosely tree-based network.** A graph $N$ on a vertex set $V$ is loosely tree-based on a set
$X \subseteq V$ when $N$ has a spanning tree whose leaves are exactly the elements of $X$: a graph
$T$ on $V$ that is a tree, whose edges are all edges of $N$, and in which the vertices of degree
$1$ (having exactly one neighbour in $T$) are exactly the elements of $X$.

Source: introduced here, for the loosely tree-based networks of [M. Hendriksen, *Tree-Based
Unrooted Nonbinary Phylogenetic Networks* (Definition 3.1, item 1, p. 4)][hendriksen2017treebased],
which are defined there for unrooted phylogenetic networks on $X$ (Definition 2.1, p. 2). -/
def LooselyTreeBased (N : SimpleGraph V) (X : Set V) : Prop :=
  ∃ T : SimpleGraph V, T ≤ N ∧ T.IsTree ∧ ∀ v, (T.neighborSet v).encard = 1 ↔ v ∈ X

/-- **Tree-based network.** A graph $N$ on a vertex set $V$ is tree-based on a set $X \subseteq V$
when $N$ has a spanning tree $T$ (a graph on $V$ that is a tree and whose edges are all edges of
$N$) such that

* the vertices of degree $1$ in $T$ are exactly the elements of $X$;
* every edge of $N$ joining two vertices that both have degree at least $4$ in $N$ is an edge of
  $T$;
* every vertex of degree $2$ in $T$ has degree $3$ in $N$.

The degree of a vertex in a graph is the number of its neighbours there, possibly infinite.

Source: introduced here, for the tree-based networks of [M. Hendriksen, *Tree-Based Unrooted
Nonbinary Phylogenetic Networks* (Definition 3.1, item 2, p. 4)][hendriksen2017treebased], which
are defined there for unrooted phylogenetic networks on $X$ (Definition 2.1, p. 2); item 2 there
does not state the condition that the leaves of $T$ be exactly $X$, which the proof of
Theorem 3.2 (p. 5) uses. -/
def TreeBased (N : SimpleGraph V) (X : Set V) : Prop :=
  ∃ T : SimpleGraph V, T ≤ N ∧ T.IsTree ∧ (∀ v, (T.neighborSet v).encard = 1 ↔ v ∈ X) ∧
    (∀ u v, N.Adj u v → 4 ≤ (N.neighborSet u).encard → 4 ≤ (N.neighborSet v).encard →
      T.Adj u v) ∧
    ∀ v, (T.neighborSet v).encard = 2 → (N.neighborSet v).encard = 3

/-- **Strictly tree-based network.** A graph $N$ on a vertex set $V$ is strictly tree-based on a
set $X \subseteq V$ when $N$ has a spanning tree $T$ (a graph on $V$ that is a tree and whose
edges are all edges of $N$) whose vertices of degree $1$ are exactly the elements of $X$ and which
contains every edge of $N$ having an end of degree at least $4$ in $N$. The degree of a vertex in a
graph is the number of its neighbours there, possibly infinite.

Source: introduced here, for the strictly tree-based networks of [M. Hendriksen, *Tree-Based
Unrooted Nonbinary Phylogenetic Networks* (Definition 3.1, item 3, p. 4)][hendriksen2017treebased],
which are defined there for unrooted phylogenetic networks on $X$ (Definition 2.1, p. 2). -/
def StrictlyTreeBased (N : SimpleGraph V) (X : Set V) : Prop :=
  ∃ T : SimpleGraph V, T ≤ N ∧ T.IsTree ∧ (∀ v, (T.neighborSet v).encard = 1 ↔ v ∈ X) ∧
    ∀ u v, N.Adj u v → 4 ≤ (N.neighborSet u).encard → T.Adj u v

/-- **The network of a blob.** Let $N$ be a graph on a vertex set $V$ and $B$ a multigraph whose
vertices are elements of $V$ and whose edges carry labels, unordered pairs of elements of $V$ that
need not be the ends of the edges; in practice $B$ is a blob of $N$ (a connected subgraph of $N$
that contains no cut edge of $N$ and is maximal with these properties). A cut edge of $N$ is an
edge $e$ that alone forms an edge cut: for some set $S$ of vertices, $e$ is the only edge of $N$
with exactly one end in $S$. The graph $B_N$ is the union of $B$ and of the cut edges of $N$ with
an end in $B$: its vertices are the vertices of $B$ and the vertices joined to a vertex of $B$ by a
cut edge of $N$, and two distinct vertices $a, b$ of it are adjacent when $B$ has an edge joining
them or when $ab$ is a cut edge of $N$ with $a$ or $b$ in $B$.

Source: introduced here, for the network $B_N$ of [M. Hendriksen, *Tree-Based Unrooted Nonbinary
Phylogenetic Networks* (§2, after Definition 2.3, p. 3)][hendriksen2017treebased], which is
defined there for a blob $B$ of an unrooted phylogenetic network $N$, with the ends of these cut
edges outside $B$ as its leaves. -/
def blobNetwork (N : SimpleGraph V) (B : Graph V (Sym2 V)) :
    SimpleGraph
      {v // v ∈ B.vertexSet ∨ ∃ u ∈ B.vertexSet, (Graph.ofSimpleGraph N).IsBridge s(u, v)} :=
  SimpleGraph.fromRel fun a b => B.Adj a b ∨
    ((Graph.ofSimpleGraph N).IsBridge s(a.1, b.1) ∧ (a.1 ∈ B.vertexSet ∨ b.1 ∈ B.vertexSet))

variable {N : SimpleGraph V} {X : Set V}

/-! ### The inclusions between the three notions -/

/-- **Tree-based networks are loosely tree-based.** Let $N$ be a graph on a vertex set $V$ and
$X \subseteq V$. If $N$ is tree-based on $X$ (it has a spanning tree $T$ whose vertices of degree
$1$ are exactly the elements of $X$, which contains every edge of $N$ between two vertices with
degree at least $4$ in $N$, and whose vertices of degree $2$ have degree $3$ in $N$), then $N$ is
loosely tree-based on $X$ (it has a spanning tree whose vertices of degree $1$ are exactly the
elements of $X$).

Source: [M. Hendriksen, *Tree-Based Unrooted Nonbinary Phylogenetic Networks* (§3, after
Definition 3.1, p. 4)][hendriksen2017treebased], which states this inclusion for unrooted
phylogenetic networks; derived here for every graph. -/
theorem TreeBased.looselyTreeBased (h : TreeBased N X) : LooselyTreeBased N X :=
  h.imp fun _ hT => ⟨hT.1, hT.2.1, hT.2.2.1⟩

/-- An extended natural number at least `2`, different from `2` and below `4` is `3`. -/
private lemma eq_three_of_two_le_of_ne_two {d : ℕ∞} (h2 : 2 ≤ d) (hne : d ≠ 2)
    (h4 : ¬ 4 ≤ d) : d = 3 := by
  have hfin : d ≠ ⊤ := by
    rintro rfl
    exact h4 le_top
  lift d to ℕ using hfin
  norm_cast at h2 hne h4 ⊢
  omega

/-- A vertex of degree `2` in a spanning subgraph `T` of a graph `N` without vertices of degree
`2` has degree `3` in `N` when `T` keeps every edge having an end of degree at least `4`. -/
private lemma encard_eq_three_of_keep (h2 : ∀ v, (N.neighborSet v).encard ≠ 2)
    {T : SimpleGraph V} (hTN : T ≤ N)
    (hkeep : ∀ u v, N.Adj u v → 4 ≤ (N.neighborSet u).encard → T.Adj u v) {v : V}
    (hv : (T.neighborSet v).encard = 2) : (N.neighborSet v).encard = 3 := by
  have hle : (T.neighborSet v).encard ≤ (N.neighborSet v).encard :=
    Set.encard_le_encard fun w hw => hTN hw
  refine eq_three_of_two_le_of_ne_two (hv ▸ hle) (h2 v) fun h4 => ?_
  have heq : T.neighborSet v = N.neighborSet v :=
    Set.Subset.antisymm (fun w hw => hTN hw) fun w hw => hkeep v w hw h4
  rw [heq] at hv
  rw [hv] at h4
  exact absurd h4 (by decide)

/-- **Strictly tree-based networks are tree-based.** Let $N$ be a graph on a vertex set $V$ in
which no vertex has degree $2$, and $X \subseteq V$. When $N$ is strictly tree-based on $X$ (it has
a spanning tree whose vertices of degree $1$ are exactly the elements of $X$ and which contains
every edge of $N$ having an end of degree at least $4$ in $N$), it is also tree-based on $X$ (it has
a spanning tree $T$ whose vertices of degree $1$ are exactly the elements of $X$, which contains
every edge of $N$ between two vertices with degree at least $4$ in $N$, and whose vertices of
degree $2$ have degree $3$ in $N$). Degrees count neighbours.

Source: [M. Hendriksen, *Tree-Based Unrooted Nonbinary Phylogenetic Networks* (§3, after
Definition 3.1, p. 4)][hendriksen2017treebased], which states this inclusion for unrooted
phylogenetic networks; derived here for every graph without vertices of degree $2$. -/
theorem StrictlyTreeBased.treeBased (h2 : ∀ v, (N.neighborSet v).encard ≠ 2)
    (h : StrictlyTreeBased N X) : TreeBased N X :=
  h.imp fun _ ⟨hTN, hT, hX, hkeep⟩ => ⟨hTN, hT, hX, fun u v huv hu _ => hkeep u v huv hu,
    fun _ hv => encard_eq_three_of_keep h2 hTN hkeep hv⟩

/-- **The three notions coincide for binary networks.** Let $N$ be a graph on a vertex set $V$ in
which every vertex has degree at most $3$ and no vertex has degree $2$, as in a binary unrooted
phylogenetic network, and $X \subseteq V$. Then $N$ is loosely tree-based on $X$ exactly when it is
tree-based on $X$, and tree-based on $X$ exactly when it is strictly tree-based on $X$. Here
loosely tree-based on $X$ means that $N$ has a spanning tree whose vertices of degree $1$ are
exactly the elements of $X$; tree-based adds that this tree contains every edge of $N$ between two
vertices with degree at least $4$ in $N$ and that its vertices of degree $2$ have degree $3$ in $N$;
strictly tree-based adds instead that it contains every edge of $N$ having an end of degree at
least $4$ in $N$. Degrees count neighbours.

Source: [M. Hendriksen, *Tree-Based Unrooted Nonbinary Phylogenetic Networks* (§3, p. 4, and §6,
p. 15)][hendriksen2017treebased], which states this for binary unrooted phylogenetic networks;
derived here for every graph with these degrees. -/
theorem treeBased_iff_of_encard_le_three (h2 : ∀ v, (N.neighborSet v).encard ≠ 2)
    (h3 : ∀ v, (N.neighborSet v).encard ≤ 3) :
    (LooselyTreeBased N X ↔ TreeBased N X) ∧ (TreeBased N X ↔ StrictlyTreeBased N X) := by
  have hvac : ∀ u, ¬ 4 ≤ (N.neighborSet u).encard := fun u h4 =>
    absurd ((h4.trans (h3 u)) : (4 : ℕ∞) ≤ 3) (by decide)
  have hstrict : LooselyTreeBased N X → StrictlyTreeBased N X := fun ⟨T, hTN, hT, hX⟩ =>
    ⟨T, hTN, hT, hX, fun u _ _ hu => absurd hu (hvac u)⟩
  exact ⟨⟨fun h => (hstrict h).treeBased h2, TreeBased.looselyTreeBased⟩,
    ⟨fun h => hstrict h.looselyTreeBased, StrictlyTreeBased.treeBased h2⟩⟩

/-! ### Networks on two leaves -/

/-- In a finite tree whose vertices of degree `1` are exactly two distinct vertices `a` and `b`,
the path from `a` to `b` passes through every vertex. -/
private lemma mem_support_of_leaves_eq_pair [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} (hleaf : ∀ v, (T.neighborSet v).encard = 1 ↔ v ∈ ({a, b} : Set V))
    {p : T.Walk a b} (hp : p.IsPath) (w : V) : w ∈ p.support := by
  classical
  have := Fintype.ofFinite V
  by_contra hw
  have hwa : w ≠ a := fun h => hw (h ▸ p.start_mem_support)
  -- the lengths of the paths that start at `a` and pass through `w`
  let s := {n | ∃ (c : V) (q : T.Walk a c), q.IsPath ∧ w ∈ q.support ∧ q.length = n}
  have hs : s.Finite := Set.Finite.subset (Set.finite_lt_nat (Fintype.card V))
    fun n ⟨_, _, hq, _, hn⟩ => hn ▸ hq.length_lt
  obtain ⟨q₀, hq₀⟩ := hT.connected.exists_isPath a w
  obtain ⟨_, ⟨c, q, hq, hwq, rfl⟩, hmax⟩ :=
    hs.exists_maximal ⟨_, ⟨w, q₀, hq₀, q₀.end_mem_support, rfl⟩⟩
  have hnil : ¬ q.Nil := fun h => hwa (by simpa [Walk.nil_iff_support_eq.mp h] using hwq)
  have hca : a ≠ c := fun h => hnil (hq.nil_iff_eq.mpr h)
  -- the last vertex `c` of a longest such path is a leaf
  have hc : T.neighborSet c = {q.penultimate} := by
    ext d
    simp only [mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun hcd => ?_, fun h => h ▸ (q.adj_penultimate hnil).symm⟩
    by_cases hd : d ∈ q.support
    · exact hT.isAcyclic.eq_penultimate_of_adj_end hq hcd hd
    · have hlen := hmax ⟨d, q.concat hcd, hq.concat hd hcd,
        q.support_subset_support_concat hcd hwq, rfl⟩
      simp only [Walk.length_concat] at hlen
      omega
  have hcb : c = b := by
    have := (hleaf c).mp (by rw [hc, Set.encard_singleton])
    rcases this with h | h
    · exact absurd h.symm hca
    · exact h
  subst hcb
  exact hw (((hT.existsUnique_path a c).unique hq hp) ▸ hwq)

/-- **On two leaves, loosely tree-based means a Hamiltonian path.** Let $N$ be a graph on a finite
vertex set $V$ and $a \ne b$ two of its vertices. Then $N$ is loosely tree-based on $\{a, b\}$ (it
has a spanning tree in which the vertices of degree $1$ are exactly $a$ and $b$) exactly when $N$
has a Hamiltonian path from $a$ to $b$: a walk from $a$ to $b$ that visits every vertex of $N$
exactly once.

Source: derived here; [M. Hendriksen, *Tree-Based Unrooted Nonbinary Phylogenetic Networks*
(Example 3.4, p. 6)][hendriksen2017treebased] uses the forward direction for the unrooted
phylogenetic network on two leaves of its Figure 2 (p. 7). -/
theorem looselyTreeBased_pair_iff_exists_isHamiltonian [Finite V] [DecidableEq V] {a b : V}
    (hab : a ≠ b) : LooselyTreeBased N {a, b} ↔ ∃ p : N.Walk a b, p.IsHamiltonian := by
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨T, hTN, hT, hleaf⟩
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath a b
    refine ⟨p.mapLe hTN, (hp.mapLe hTN).isHamiltonian_of_mem fun w => ?_⟩
    rw [Walk.support_mapLe_eq_support]
    exact mem_support_of_leaves_eq_pair hT hleaf hp w
  · rintro ⟨p, hp⟩
    have hpath := hp.isPath
    have hnil : ¬ p.Nil := fun h => hab (hpath.nil_iff_eq.mp h)
    refine ⟨p.toSubgraph.spanningCoe, fun u v h => h.adj_sub, ?_, fun v => ?_⟩
    · rw [isTree_iff_connected_and_card]
      refine ⟨(Subgraph.spanningCoeEquivCoeOfSpanning _ fun v => ?_).connected_iff.mpr
        p.toSubgraph_connected, ?_⟩
      · exact (Walk.mem_verts_toSubgraph p).mpr (hp.mem_support v)
      · rw [Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph, Nat.card_coe_set_eq,
          hpath.isTrail.ncard_edgeSet, Nat.card_eq_fintype_card, hp.length_add_one_eq]
    · change (p.toSubgraph.neighborSet v).encard = 1 ↔ v ∈ ({a, b} : Set V)
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support v)
      have hinj := hpath.getVert_injOn
      by_cases h0 : i = 0
      · subst h0
        simp [hpath.neighborSet_toSubgraph_startpoint hnil]
      · by_cases hl : i = p.length
        · subst hl
          simp [hpath.neighborSet_toSubgraph_endpoint hnil]
        · have hlt : i < p.length := lt_of_le_of_ne hi hl
          rw [← p.finite_neighborSet_toSubgraph.cast_ncard_eq,
            hpath.ncard_neighborSet_toSubgraph_internal_eq_two h0 hlt]
          have ha : p.getVert i ≠ a := fun h => h0 (hinj (by simpa using hi)
            (by simp : (0 : ℕ) ∈ {j | j ≤ p.length}) (by simpa using h))
          have hb : p.getVert i ≠ b := fun h => hl (hinj (by simpa using hi)
            (by simp : p.length ∈ {j | j ≤ p.length}) (by simpa using h))
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ha, hb, or_self, iff_false]
          decide

/-! ### Building networks from trees -/

/-- An end `x` of an edge `x y` of a network `N` that a spanning tree `B` of `N` with the same
leaves omits has degree at least `4` in `N` when it does not have degree `2` in `B`. -/
private lemma four_le_of_not_adj (hN : IsPhylogeneticNetwork N X) {B : SimpleGraph V}
    (hBN : B ≤ N) (hB : B.IsTree) (hX : ∀ v, (B.neighborSet v).encard = 1 ↔ v ∈ X)
    {x y : V} (hxy : N.Adj x y) (hnxy : ¬ B.Adj x y) (hx2 : (B.neighborSet x).encard ≠ 2) :
    4 ≤ (N.neighborSet x).encard := by
  have := hN.finite
  have : Nontrivial V := ⟨⟨x, y, hxy.ne⟩⟩
  have h0 : (B.neighborSet x).encard ≠ 0 := fun h =>
    hB.connected.preconnected.not_isIsolated x fun w hw => Set.encard_ne_zero_of_mem hw h
  have h1 : (B.neighborSet x).encard ≠ 1 := by
    intro h1
    obtain ⟨w, hw⟩ := Set.encard_eq_one.mp h1
    obtain ⟨y', hy'⟩ := Set.encard_eq_one.mp ((hN.encard_neighborSet_eq_one_iff x).mpr
      ((hX x).mp h1))
    have hxw : B.Adj x w := show w ∈ B.neighborSet x from hw ▸ rfl
    have hwy : w = y := by
      have hw' : w ∈ N.neighborSet x := hBN hxw
      have hy : y ∈ N.neighborSet x := hxy
      rw [hy'] at hw' hy
      exact hw'.trans hy.symm
    exact hnxy (hwy ▸ hxw)
  have hins : insert y (B.neighborSet x) ⊆ N.neighborSet x :=
    Set.insert_subset hxy fun w hw => hBN hw
  have hle := Set.encard_le_encard hins
  rw [Set.encard_insert_of_notMem hnxy] at hle
  have hfin := (B.neighborSet x).toFinite
  rw [← hfin.cast_ncard_eq] at h0 h1 hx2 hle
  have h3 : (3 : ℕ∞) ≤ (B.neighborSet x).ncard := by
    norm_cast at h0 h1 hx2 ⊢
    omega
  exact le_trans (by decide : (4 : ℕ∞) ≤ 3 + 1) (le_trans (add_le_add h3 le_rfl) hle)

/-- **Tree-based networks are subdivided trees with added edges.** Let $N$ be an unrooted
phylogenetic network on a vertex set $V$ with leaf set $X$: $V$ is finite, $X$ is non-empty, $N$
is connected, no vertex has degree $2$, and the vertices of degree $1$ are exactly the elements of
$X$. Such an $N$ is tree-based on $X$ exactly when $N$ arises from an unrooted phylogenetic tree on
$X$ by subdividing edges and adding edges, each with two attachment points as ends or with one
attachment point and one original vertex of the tree as ends, every attachment point ending with
degree $3$. Precisely, $N$ is tree-based on $X$ exactly when there are a graph $T$ on a vertex set
$W$, a map $\varphi : W \to V$ and a graph $S$ on $V$ such that

* $T$ is a tree and an unrooted phylogenetic network on the set $\varphi^{-1}(X)$, and every
  element of $X$ is a value of $\varphi$;
* $S$ arises from $T$ by subdividing edges, $\varphi$ sending each vertex of $T$ to the vertex of
  $S$ it becomes; the vertices of $S$ that are not values of $\varphi$ are the attachment points;
* every edge of $S$ is an edge of $N$;
* every attachment point has degree $3$ in $N$;
* every edge of $N$ that is not an edge of $S$ has an attachment point as an end.

Subdividing an edge $uv$ deletes it, adds a new vertex $z$ and adds the edges $uz$ and $zv$;
subdividing edges repeats this finitely many times, possibly on edges created before. Tree-based
on $X$ means that $N$ has a spanning tree whose vertices of degree $1$ are exactly the elements of
$X$, which contains every edge of $N$ between two vertices with degree at least $4$ in $N$, and
whose vertices of degree $2$ have degree $3$ in $N$. Degrees count neighbours.

Source: [M. Hendriksen, *Tree-Based Unrooted Nonbinary Phylogenetic Networks* (Theorem 3.2,
pp. 5–6)][hendriksen2017treebased], where the starting tree is a phylogenetic tree (§2, p. 2) to
whose leaves no edge is added (proof, p. 5). -/
theorem treeBased_iff_exists_isSubdivision {V : Type u} {N : SimpleGraph V} {X : Set V}
    (hN : IsPhylogeneticNetwork N X) :
    TreeBased N X ↔ ∃ (W : Type u) (T : SimpleGraph W) (φ : W → V) (S : SimpleGraph V),
      T.IsTree ∧ IsPhylogeneticNetwork T (φ ⁻¹' X) ∧ X ⊆ Set.range φ ∧ IsSubdivision T S φ ∧
      S ≤ N ∧ (∀ x, x ∉ Set.range φ → (N.neighborSet x).encard = 3) ∧
      ∀ x y, N.Adj x y → ¬ S.Adj x y → x ∉ Set.range φ ∨ y ∉ Set.range φ := by
  have := hN.finite
  constructor
  · rintro ⟨B, hBN, hB, hX, hkeep, h3⟩
    obtain ⟨W, T, φ, hsub, hT, -, hrange⟩ := hB.exists_isSubdivision
    have hmem : ∀ x, x ∈ Set.range φ ↔ (B.neighborSet x).encard ≠ 2 := fun x => by
      rw [hrange]
      rfl
    have hXrange : X ⊆ Set.range φ := fun x hx => (hmem x).mpr (by
      rw [(hX x).mpr hx]
      decide)
    refine ⟨W, T, φ, B, hT, ⟨Finite.of_injective φ hsub.injective, ?_, hT.connected,
      fun w => ?_, fun w => ?_⟩, hXrange, hsub, hBN, fun x hx => h3 x ?_,
      fun x y hxy hnxy => ?_⟩
    · obtain ⟨x, hx⟩ := hN.nonempty
      obtain ⟨w, rfl⟩ := hXrange hx
      exact ⟨w, hx⟩
    · rw [← hsub.encard_neighborSet_apply]
      exact (hmem _).mp ⟨w, rfl⟩
    · rw [← hsub.encard_neighborSet_apply]
      exact hX _
    · by_contra h
      exact hx ((hmem x).mpr h)
    · by_contra h
      obtain ⟨hx, hy⟩ := not_or.mp h
      exact hnxy (hkeep x y hxy
        (four_le_of_not_adj hN hBN hB hX hxy hnxy ((hmem x).mp (not_not.mp hx)))
        (four_le_of_not_adj hN hBN hB hX hxy.symm (fun h' => hnxy h'.symm)
          ((hmem y).mp (not_not.mp hy))))
  · rintro ⟨W, T, φ, S, hT, hTnet, hXrange, hsub, hSN, h3, hadd⟩
    refine ⟨S, hSN, hsub.isTree_iff.mp hT, fun v => ⟨fun hv => ?_, fun hv => ?_⟩,
      fun x y hxy hx hy => ?_, fun v hv => ?_⟩
    · by_cases hr : v ∈ Set.range φ
      · obtain ⟨w, rfl⟩ := hr
        rw [hsub.encard_neighborSet_apply] at hv
        exact (hTnet.encard_neighborSet_eq_one_iff w).mp hv
      · rw [hsub.encard_neighborSet_of_notMem_range hr] at hv
        exact absurd hv (by decide)
    · obtain ⟨w, rfl⟩ := hXrange hv
      rw [hsub.encard_neighborSet_apply]
      exact (hTnet.encard_neighborSet_eq_one_iff w).mpr hv
    · by_contra hnxy
      rcases hadd x y hxy hnxy with h | h
      · rw [h3 x h] at hx
        exact absurd hx (by decide)
      · rw [h3 y h] at hy
        exact absurd hy (by decide)
    · refine h3 v fun ⟨w, hw⟩ => ?_
      rw [← hw, hsub.encard_neighborSet_apply] at hv
      exact hTnet.encard_neighborSet_ne_two w hv

/-- **Strictly tree-based networks are subdivided trees with edges between attachment points.**
Let $N$ be an unrooted phylogenetic network on a vertex set $V$ with leaf set $X$: $V$ is finite,
$X$ is non-empty, $N$ is connected, no vertex has degree $2$, and the vertices of degree $1$ are
exactly the elements of $X$. Then $N$ is strictly tree-based on $X$ exactly when $N$ arises from a
tree by subdividing edges and adding edges between attachment points only, every attachment point
ending with degree $3$. Precisely, $N$ is strictly tree-based on $X$ exactly when there are a graph
$T$ on a vertex set $W$, a map $\varphi : W \to V$ and a graph $S$ on $V$ such that

* $T$ is a tree;
* $S$ arises from $T$ by subdividing edges, $\varphi$ sending each vertex of $T$ to the vertex of
  $S$ it becomes; the vertices of $S$ that are not values of $\varphi$ are the attachment points;
* every edge of $S$ is an edge of $N$;
* every attachment point has degree $3$ in $N$;
* both ends of every edge of $N$ that is not an edge of $S$ are attachment points.

Subdividing an edge $uv$ deletes it, adds a new vertex $z$ and adds the edges $uz$ and $zv$;
subdividing edges repeats this finitely many times, possibly on edges created before. Strictly
tree-based on $X$ means that $N$ has a spanning tree whose vertices of degree $1$ are exactly the
elements of $X$ and which contains every edge of $N$ having an end of degree at least $4$ in $N$.
Degrees count neighbours.

Source: [M. Hendriksen, *Tree-Based Unrooted Nonbinary Phylogenetic Networks* (Theorem 3.3,
p. 6)][hendriksen2017treebased], whose trees are phylogenetic trees (§2, p. 2); derived here with
any tree as the starting tree. -/
theorem strictlyTreeBased_iff_exists_isSubdivision {V : Type u} {N : SimpleGraph V} {X : Set V}
    (hN : IsPhylogeneticNetwork N X) :
    StrictlyTreeBased N X ↔ ∃ (W : Type u) (T : SimpleGraph W) (φ : W → V) (S : SimpleGraph V),
      T.IsTree ∧ IsSubdivision T S φ ∧ S ≤ N ∧
      (∀ x, x ∉ Set.range φ → (N.neighborSet x).encard = 3) ∧
      ∀ x y, N.Adj x y → ¬ S.Adj x y → x ∉ Set.range φ ∧ y ∉ Set.range φ := by
  have := hN.finite
  constructor
  · rintro ⟨B, hBN, hB, hX, hkeep⟩
    obtain ⟨W, T, φ, hsub, hT, -, hrange⟩ := hB.exists_isSubdivision
    have hmem : ∀ x, x ∈ Set.range φ ↔ (B.neighborSet x).encard ≠ 2 := fun x => by
      rw [hrange]
      rfl
    have hend : ∀ x y, N.Adj x y → ¬ B.Adj x y → x ∉ Set.range φ := fun x y hxy hnxy hx =>
      hnxy (hkeep x y hxy (four_le_of_not_adj hN hBN hB hX hxy hnxy ((hmem x).mp hx)))
    refine ⟨W, T, φ, B, hT, hsub, hBN, fun x hx => ?_,
      fun x y hxy hnxy => ⟨hend x y hxy hnxy, hend y x hxy.symm fun h => hnxy h.symm⟩⟩
    refine encard_eq_three_of_keep hN.encard_neighborSet_ne_two hBN hkeep ?_
    by_contra h
    exact hx ((hmem x).mpr h)
  · rintro ⟨W, T, φ, S, hT, hsub, hSN, h3, hadd⟩
    -- an original vertex has the same neighbours in `S` and in `N`
    have horig : ∀ w, S.neighborSet (φ w) = N.neighborSet (φ w) := fun w =>
      Set.Subset.antisymm (fun y hy => hSN hy) fun y hy => by
        by_contra hS
        exact (hadd _ y hy hS).1 ⟨w, rfl⟩
    refine ⟨S, hSN, hsub.isTree_iff.mp hT, fun v => ⟨fun hv => ?_, fun hv => ?_⟩,
      fun x y hxy hx => ?_⟩
    · by_cases hr : v ∈ Set.range φ
      · obtain ⟨w, rfl⟩ := hr
        rw [horig] at hv
        exact (hN.encard_neighborSet_eq_one_iff _).mp hv
      · rw [hsub.encard_neighborSet_of_notMem_range hr] at hv
        exact absurd hv (by decide)
    · have hv1 := (hN.encard_neighborSet_eq_one_iff v).mpr hv
      by_cases hr : v ∈ Set.range φ
      · obtain ⟨w, rfl⟩ := hr
        rwa [horig]
      · rw [h3 v hr] at hv1
        exact absurd hv1 (by decide)
    · by_contra hnxy
      rw [h3 x (hadd x y hxy hnxy).1] at hx
      exact absurd hx (by decide)

/-! ### Examples -/

section Examples

/-- A triangle of three vertices of degree `4`, each carrying two leaves. -/
private abbrev triangleFour : SimpleGraph (Fin 9) :=
  fromEdgeSet ↑({s(0, 1), s(1, 2), s(0, 2), s(0, 3), s(0, 4), s(1, 5), s(1, 6), s(2, 7),
    s(2, 8)} : Finset (Sym2 (Fin 9)))

/-- `triangleFour` without the edge `0 1`. -/
private abbrev triangleFourTree : SimpleGraph (Fin 9) :=
  fromEdgeSet ↑({s(1, 2), s(0, 2), s(0, 3), s(0, 4), s(1, 5), s(1, 6), s(2, 7),
    s(2, 8)} : Finset (Sym2 (Fin 9)))

/-- A triangle of two vertices of degree `4` and one of degree `3`, with five leaves. -/
private abbrev triangleThree : SimpleGraph (Fin 8) :=
  fromEdgeSet ↑({s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(0, 4), s(1, 5), s(1, 6),
    s(2, 7)} : Finset (Sym2 (Fin 8)))

/-- `triangleThree` without the edge `0 2`. -/
private abbrev triangleThreeTree : SimpleGraph (Fin 8) :=
  fromEdgeSet ↑({s(0, 1), s(1, 2), s(0, 3), s(0, 4), s(1, 5), s(1, 6),
    s(2, 7)} : Finset (Sym2 (Fin 8)))

/-- A network on the two leaves `0` and `8`: the vertices `2`, `3`, `4` have all their neighbours
among `1`, `5`, `6`. -/
private abbrev twoLeafNetwork : SimpleGraph (Fin 9) :=
  fromEdgeSet ↑({s(0, 1), s(1, 2), s(1, 3), s(1, 4), s(2, 5), s(2, 6), s(3, 5), s(3, 6),
    s(4, 5), s(4, 6), s(5, 7), s(6, 7), s(7, 8)} : Finset (Sym2 (Fin 9)))

/-- **Loose tree-basedness does not imply tree-basedness.** There are a graph $N$ on the vertex
set $\{0, 1, \ldots, 8\}$ and a set $X$ of its vertices such that $N$ is an unrooted phylogenetic
network on $X$ ($N$ is connected, no vertex has degree $2$, and the vertices of degree $1$ are
exactly the elements of the non-empty set $X$), $N$ is loosely tree-based on $X$ (it has a spanning
tree whose vertices of degree $1$ are exactly the elements of $X$), and $N$ is not tree-based on
$X$ (no such spanning tree contains every edge of $N$ between two vertices with degree at least $4$
in $N$ and has all its vertices of degree $2$ of degree $3$ in $N$). Degrees count neighbours.

Source: derived here; [M. Hendriksen, *Tree-Based Unrooted Nonbinary Phylogenetic Networks*
(Figure 1 (i), p. 5)][hendriksen2017treebased] shows such a network. -/
theorem exists_looselyTreeBased_and_not_treeBased :
    ∃ (N : SimpleGraph (Fin 9)) (X : Set (Fin 9)), IsPhylogeneticNetwork N X ∧
      LooselyTreeBased N X ∧ ¬ TreeBased N X := by
  refine ⟨triangleFour, {v | 3 ≤ v.val},
    ⟨inferInstance, ⟨3, by decide⟩, by decide, fun v => ?_, fun v => ?_⟩, ?_, ?_⟩
  · rw [encard_neighborSet]
    exact_mod_cast (by decide : ∀ v, triangleFour.degree v ≠ 2) v
  · rw [encard_neighborSet, Nat.cast_eq_one]
    exact (by decide : ∀ v : Fin 9, triangleFour.degree v = 1 ↔ 3 ≤ v.val) v
  · have hle : ∀ u v, triangleFourTree.Adj u v → triangleFour.Adj u v := by decide
    refine ⟨triangleFourTree, fun u v h => hle u v h,
      isTree_iff_connected_and_card.mpr ⟨by decide, ?_⟩, fun v => ?_⟩
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
      simp only [edgeFinset, edgeSet_fromEdgeSet, Fin.isValue, Finset.coe_insert,
        Finset.coe_singleton, Set.toFinset_sdiff, Set.toFinset_insert, Set.toFinset_singleton,
        Fintype.card_fin, Nat.reduceEqDiff]
      decide
    · rw [encard_neighborSet, Nat.cast_eq_one]
      exact (by decide : ∀ v : Fin 9, triangleFourTree.degree v = 1 ↔ 3 ≤ v.val) v
  · rintro ⟨T, -, hT, -, hkeep, -⟩
    have h4 : ∀ v : Fin 9, v.val < 3 → 4 ≤ (triangleFour.neighborSet v).encard := by
      intro v hv
      rw [encard_neighborSet]
      exact_mod_cast (by decide : ∀ v : Fin 9, v.val < 3 → 4 ≤ triangleFour.degree v) v hv
    have hadj : ∀ u v : Fin 9, u.val < 3 → v.val < 3 → u ≠ v → T.Adj u v := fun u v hu hv huv =>
      hkeep u v ((by decide : ∀ u v : Fin 9, u.val < 3 → v.val < 3 → u ≠ v →
        triangleFour.Adj u v) u v hu hv huv) (h4 u hu) (h4 v hv)
    exact hT.isAcyclic.cliqueFree_three {0, 1, 2} (is3Clique_triple_iff.mpr
      ⟨hadj 0 1 (by decide) (by decide) (by decide), hadj 0 2 (by decide) (by decide) (by decide),
        hadj 1 2 (by decide) (by decide) (by decide)⟩)

/-- **Tree-basedness does not imply strict tree-basedness.** There are a graph $N$ on the vertex
set $\{0, 1, \ldots, 7\}$ and a set $X$ of its vertices such that $N$ is an unrooted phylogenetic
network on $X$ ($N$ is connected, no vertex has degree $2$, and the vertices of degree $1$ are
exactly the elements of the non-empty set $X$), $N$ is tree-based on $X$ (it has a spanning tree
whose vertices of degree $1$ are exactly the elements of $X$, which contains every edge of $N$
between two vertices with degree at least $4$ in $N$, and whose vertices of degree $2$ have degree
$3$ in $N$), and $N$ is not strictly tree-based on $X$ (no spanning tree whose vertices of degree
$1$ are exactly the elements of $X$ contains every edge of $N$ having an end of degree at least $4$
in $N$). Degrees count neighbours.

Source: derived here; [M. Hendriksen, *Tree-Based Unrooted Nonbinary Phylogenetic Networks*
(Figure 1 (ii), p. 5)][hendriksen2017treebased] shows such a network. -/
theorem exists_treeBased_and_not_strictlyTreeBased :
    ∃ (N : SimpleGraph (Fin 8)) (X : Set (Fin 8)), IsPhylogeneticNetwork N X ∧
      TreeBased N X ∧ ¬ StrictlyTreeBased N X := by
  refine ⟨triangleThree, {v | 3 ≤ v.val},
    ⟨inferInstance, ⟨3, by decide⟩, by decide, fun v => ?_, fun v => ?_⟩, ?_, ?_⟩
  · rw [encard_neighborSet]
    exact_mod_cast (by decide : ∀ v, triangleThree.degree v ≠ 2) v
  · rw [encard_neighborSet, Nat.cast_eq_one]
    exact (by decide : ∀ v : Fin 8, triangleThree.degree v = 1 ↔ 3 ≤ v.val) v
  · have hle : ∀ u v, triangleThreeTree.Adj u v → triangleThree.Adj u v := by decide
    refine ⟨triangleThreeTree, fun u v h => hle u v h,
      isTree_iff_connected_and_card.mpr ⟨by decide, ?_⟩, fun v => ?_, fun u v huv hu hv => ?_,
      fun v hv => ?_⟩
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
      simp only [edgeFinset, edgeSet_fromEdgeSet, Fin.isValue, Finset.coe_insert,
        Finset.coe_singleton, Set.toFinset_sdiff, Set.toFinset_insert, Set.toFinset_singleton,
        Fintype.card_fin, Nat.reduceEqDiff]
      decide
    · rw [encard_neighborSet, Nat.cast_eq_one]
      exact (by decide : ∀ v : Fin 8, triangleThreeTree.degree v = 1 ↔ 3 ≤ v.val) v
    · rw [encard_neighborSet] at hu hv
      exact (by decide : ∀ u v : Fin 8, triangleThree.Adj u v → 4 ≤ triangleThree.degree u →
        4 ≤ triangleThree.degree v → triangleThreeTree.Adj u v) u v huv
        (by exact_mod_cast hu) (by exact_mod_cast hv)
    · rw [encard_neighborSet] at hv ⊢
      exact_mod_cast (by decide : ∀ v : Fin 8, triangleThreeTree.degree v = 2 →
        triangleThree.degree v = 3) v (by exact_mod_cast hv)
  · rintro ⟨T, -, hT, -, hkeep⟩
    have h4 : ∀ v : Fin 8, v.val < 2 → 4 ≤ (triangleThree.neighborSet v).encard := by
      intro v hv
      rw [encard_neighborSet]
      exact_mod_cast (by decide : ∀ v : Fin 8, v.val < 2 → 4 ≤ triangleThree.degree v) v hv
    have hadj : ∀ u v : Fin 8, u.val < 2 → v.val < 3 → u ≠ v → T.Adj u v := fun u v hu hv huv =>
      hkeep u v ((by decide : ∀ u v : Fin 8, u.val < 2 → v.val < 3 → u ≠ v →
        triangleThree.Adj u v) u v hu hv huv) (h4 u hu)
    exact hT.isAcyclic.cliqueFree_three {0, 1, 2} (is3Clique_triple_iff.mpr
      ⟨hadj 0 1 (by decide) (by decide) (by decide), hadj 0 2 (by decide) (by decide) (by decide),
        hadj 1 2 (by decide) (by decide) (by decide)⟩)

/-- **Some network with a vertex of degree at least four is not loosely tree-based.** There are
a graph $N$ on the vertex set $\{0, 1, \ldots, 8\}$ and a set $X$ of its vertices such that $N$ is
an unrooted phylogenetic network on $X$ ($N$ is connected, no vertex has degree $2$, and the
vertices of degree $1$ are exactly the elements of the non-empty set $X$), some vertex of $N$ has
degree at least $4$, and $N$ is not loosely tree-based on $X$ (no spanning tree of $N$ has exactly
the elements of $X$ as its vertices of degree $1$). Degrees count neighbours.

Source: derived here; [M. Hendriksen, *Tree-Based Unrooted Nonbinary Phylogenetic Networks*
(Example 3.4, p. 6, and Figure 2, p. 7)][hendriksen2017treebased] gives such a network, on two
leaves. -/
theorem exists_not_looselyTreeBased :
    ∃ (N : SimpleGraph (Fin 9)) (X : Set (Fin 9)), IsPhylogeneticNetwork N X ∧
      (∃ v, 4 ≤ (N.neighborSet v).encard) ∧ ¬ LooselyTreeBased N X := by
  refine ⟨twoLeafNetwork, {0, 8},
    ⟨inferInstance, ⟨0, by simp⟩, by decide, fun v => ?_, fun v => ?_⟩, ⟨1, ?_⟩, ?_⟩
  · rw [encard_neighborSet]
    exact_mod_cast (by decide : ∀ v, twoLeafNetwork.degree v ≠ 2) v
  · rw [encard_neighborSet, Nat.cast_eq_one]
    simpa using (by decide : ∀ v : Fin 9, twoLeafNetwork.degree v = 1 ↔ v = 0 ∨ v = 8) v
  · rw [encard_neighborSet]
    exact_mod_cast (by decide : 4 ≤ twoLeafNetwork.degree 1)
  · rintro ⟨T, hTN, hT, hX⟩
    -- every vertex other than the two leaves has degree at least `2` in `T`
    have h2 : ∀ v : Fin 9, v ≠ 0 → v ≠ 8 → 2 ≤ (T.incidenceSet v).encard := by
      intro v h0 h8
      rw [Set.encard_congr (T.incidenceSetEquivNeighborSet v)]
      have h1 : (T.neighborSet v).encard ≠ 1 := fun h => by
        have hv := (hX v).mp h
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        exact hv.elim h0 h8
      have h0' : (T.neighborSet v).encard ≠ 0 := fun h =>
        hT.connected.preconnected.not_isIsolated v fun w hw => Set.encard_ne_zero_of_mem hw h
      rw [← (T.neighborSet v).toFinite.cast_ncard_eq] at h1 h0' ⊢
      norm_cast at h1 h0' ⊢
      omega
    have hnadj : ∀ u v : Fin 9, ¬ twoLeafNetwork.Adj u v → ¬ T.Adj u v :=
      fun u v h hT => h (hTN hT)
    have hdisj : ∀ u v : Fin 9, u ≠ v → ¬ twoLeafNetwork.Adj u v →
        Disjoint (T.incidenceSet u) (T.incidenceSet v) := fun u v huv h =>
      Set.disjoint_iff_inter_eq_empty.mpr
        (T.incidenceSet_inter_incidenceSet_of_not_adj (hnadj u v h) huv)
    have h01 : s(0, 1) ∉ T.incidenceSet 2 ∪ T.incidenceSet 3 ∪ T.incidenceSet 4 ∪
        T.incidenceSet 7 := by
      simp [incidenceSet]
    have hsub : {s(0, 1)} ∪ (T.incidenceSet 2 ∪ T.incidenceSet 3 ∪ T.incidenceSet 4 ∪
        T.incidenceSet 7) ⊆ T.edgeSet := by
      refine Set.union_subset (Set.singleton_subset_iff.mpr ?_) ?_
      · obtain ⟨w, hw⟩ := Set.encard_eq_one.mp ((hX 0).mpr (by simp))
        have h0w : T.Adj 0 w := by
          change w ∈ T.neighborSet 0
          rw [hw]
          rfl
        have hw1 : w = 1 :=
          (by decide : ∀ w : Fin 9, twoLeafNetwork.Adj 0 w → w = 1) w (hTN h0w)
        exact hw1 ▸ h0w
      · exact Set.union_subset (Set.union_subset (Set.union_subset (fun e he => he.1)
          fun e he => he.1) fun e he => he.1) fun e he => he.1
    have hcard : T.edgeSet.encard = 8 := by
      have := hT.ncard_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
      rw [← T.edgeSet.toFinite.cast_ncard_eq]
      norm_cast
      omega
    have hunion : ({s(0, 1)} ∪ (T.incidenceSet 2 ∪ T.incidenceSet 3 ∪ T.incidenceSet 4 ∪
        T.incidenceSet 7)).encard = 1 + ((T.incidenceSet 2).encard + (T.incidenceSet 3).encard +
          (T.incidenceSet 4).encard + (T.incidenceSet 7).encard) := by
      rw [Set.encard_union_eq (Set.disjoint_singleton_left.mpr h01), Set.encard_singleton,
        Set.encard_union_eq (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
          ⟨hdisj 2 7 (by decide) (by decide), hdisj 3 7 (by decide) (by decide)⟩,
          hdisj 4 7 (by decide) (by decide)⟩),
        Set.encard_union_eq (Set.disjoint_union_left.mpr ⟨hdisj 2 4 (by decide) (by decide),
          hdisj 3 4 (by decide) (by decide)⟩),
        Set.encard_union_eq (hdisj 2 3 (by decide) (by decide))]
    have hle := Set.encard_le_encard hsub
    rw [hunion, hcard] at hle
    have h9 : (9 : ℕ∞) ≤ 1 + ((T.incidenceSet 2).encard + (T.incidenceSet 3).encard +
        (T.incidenceSet 4).encard + (T.incidenceSet 7).encard) := by
      have := add_le_add (add_le_add (add_le_add (h2 2 (by decide) (by decide))
        (h2 3 (by decide) (by decide))) (h2 4 (by decide) (by decide)))
        (h2 7 (by decide) (by decide))
      exact le_trans (by decide : (9 : ℕ∞) ≤ 1 + (2 + 2 + 2 + 2)) (add_le_add le_rfl this)
    exact absurd (h9.trans hle) (by decide)

end Examples

end Domains.Biology.Phylogenetics.UnrootedTreeBasedNetworks
