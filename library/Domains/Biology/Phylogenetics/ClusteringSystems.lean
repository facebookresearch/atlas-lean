/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Domains.Biology.Phylogenetics.PhylogeneticShapley
public import Mathlib.Order.Atoms
import Mathlib.Order.Interval.Finset.Basic

/-!
# Clustering systems of networks

A network on a finite set $X$ of taxa is a finite directed acyclic graph with exactly one vertex
without a parent, its root, whose leaves are the taxa. The cluster $C(v)$ of a vertex $v$ is the
set of taxa that can be reached from $v$, and the clusters of all vertices form the clustering
system $\mathscr C_N$ of the network $N$. This module defines these notions and the classes of
networks that [Hellmuth, Schaller and Stadler][hellmuth2022clustering] compare, and proves that
the Hasse diagram of a clustering system is its unique regular network and that the closed
clustering systems are those of lca-networks.

## Main definitions

* `IsNetwork`: networks on a set of taxa, whose leaves are labelled by the taxa.
* `clusters`, `IsClusteringSystem`: the hardwired clusters of a network, and clustering systems.
* `hasse`, `hasseLeaf`: the Hasse diagram of a family of sets, and its vertex $\{x\}$ of a
  taxon $x$.
* `IsRegularNetwork`, `PathClusterComparable`, `IsShortcut`, `IsSemiRegular`, `IsHybrid`,
  `IsSeparated`, `IsPhylogenetic`, `IsClusterNetwork`: classes of networks, vertices and arcs.
* `LabelledDigraph`, `LabelledDigraph.removeArc`, `LabelledDigraph.contract`, `ReductionStep`,
  `IsLeastResolved`: shortcut removal and arc contraction, and least-resolved networks.
* `expandHybrids`: the expansion of every hybrid vertex.
* `IsIntersectionClosed`, `IsLca`, `IsLcaNetwork`: closed clustering systems, least common
  ancestors and lca-networks.

## Main results

* `isClusteringSystem_clusters`: the clusters of a network form a clustering system.
* `descendantTaxa_subset_of_reflTransGen`, `descendantTaxa_lab`, `descendantTaxa_nonempty`,
  `IsNetwork.reflTransGen_of_mem_roots`, `IsNetwork.descendantTaxa_of_mem_roots`,
  `exists_isLca_of_subset`: clusters shrink along paths, the cluster of a taxon is the singleton,
  clusters are nonempty, the root reaches every vertex and has cluster $X$, and least common
  ancestors exist below every common ancestor.
* `transGen_hasse_iff`, `reflTransGen_hasse_iff`, `descendantTaxa_hasse`, `clusters_hasse`,
  `isNetwork_hasse`, `isRegularNetwork_hasse`, `isLcaNetwork_hasse`: in a Hasse diagram,
  reachability is inclusion and the cluster of a vertex is the vertex itself; the Hasse diagram of
  a clustering system $\mathscr C$ is a regular network with clustering system $\mathscr C$, and
  an lca-network when $\mathscr C$ is closed.
* `hasse_isRegularNetwork_and_unique`: the Hasse diagram of a clustering system $\mathscr C$ is a
  regular network with clustering system $\mathscr C$, and every regular network with clustering
  system $\mathscr C$ is isomorphic to it by an isomorphism that fixes the taxa.
* `isIntersectionClosed_iff_exists_isLcaNetwork`: a clustering system is closed if and only if
  it is the clustering system of an lca-network, and the Hasse diagram of a closed clustering
  system is an lca-network.

The characterizations of regular networks and of cluster networks, and the unique cluster network
of a clustering system, are stated in `WantedExt.Biology.Phylogenetics.ClusteringSystemsWanted`.

## Implementation notes

The taxa form a finite type `X`, and a network labels its leaves by an injective map
`lab : X → V`; the cluster of a vertex `v` is `descendantTaxa G lab v`. The vertices of the
Hasse diagram `hasse 𝒞` are the members of `𝒞`, ordered by inclusion. Arc contraction deletes a
vertex and so changes the vertex type; the reduction steps therefore act on the bundled digraphs
`LabelledDigraph X`.

## References

* [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
  networks*][hellmuth2022clustering]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.ClusteringSystems

open Relation
open WantedExt.Biology.PhylogeneticShapleyWanted (descendantTaxa)
open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts (inDegree)
open Digraph.SecondNeighborhood (outDegree)

universe u v

variable {X : Type u} {V : Type v}

/-! ### Networks and clustering systems -/

/-- **Networks on a set of taxa.** A finite directed graph $G$, with a labelling of the taxa $X$
by vertices, is a *network on $X$* if it is acyclic, exactly one vertex of $G$ (the root) has no
parent, the labelling is injective, and the vertices without children (the leaves) are exactly
the vertices of the taxa.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Definition 3.1 and "a network on X", p. 5)][hellmuth2022clustering], where the taxa
are the leaves themselves. -/
def IsNetwork [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (lab : X → V) : Prop :=
  G.IsAcyclic ∧ G.roots.card = 1 ∧ Function.Injective lab ∧
    ∀ w, w ∈ G.leaves ↔ w ∈ Set.range lab

/-- **The hardwired clusters of a network.** The family

$$\mathscr C_N = \{C(v) : v \in V(N)\}$$

of the clusters of all vertices of a network $N$, where the cluster $C(v)$ of a vertex $v$
(`descendantTaxa G lab v`) is the set of taxa whose vertex can be reached from $v$ by a directed
path, possibly of length $0$. Its members are the hardwired clusters of $N$.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Definition 3.4, p. 5, and the paragraph after Figure 1, p. 6)][hellmuth2022clustering].
-/
noncomputable def clusters [Fintype V] [Fintype X] [DecidableEq X] (G : Digraph V)
    (lab : X → V) : Finset (Finset X) :=
  Finset.univ.image (descendantTaxa G lab)

/-- **Clustering systems.** A family $\mathscr C$ of subsets of a finite set $X$ is a
*clustering system on $X$* if $\emptyset \notin \mathscr C$, $X \in \mathscr C$ and
$\{x\} \in \mathscr C$ for every $x \in X$.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Definition 3.5, p. 6)][hellmuth2022clustering]. -/
def IsClusteringSystem [Fintype X] (𝒞 : Finset (Finset X)) : Prop :=
  ∅ ∉ 𝒞 ∧ Finset.univ ∈ 𝒞 ∧ ∀ x : X, {x} ∈ 𝒞

/-- **The Hasse diagram of a family of sets.** The directed graph $\mathscr H[\mathscr C]$ whose
vertices are the members of a family $\mathscr C$ of sets, with an arc from $C$ to $C'$ when $C$
covers $C'$ in $(\mathscr C, \subseteq)$: $C' \subsetneq C$, and no $C'' \in \mathscr C$
satisfies $C' \subsetneq C'' \subsetneq C$.

Source: introduced here, for the Hasse diagram $\mathscr H(\mathscr C)$ of [M. Hellmuth,
D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic networks* (the paragraph
before Lemma 3.38, p. 15)][hellmuth2022clustering], which is defined there for clustering
systems. -/
def hasse (𝒞 : Finset (Finset X)) : Digraph 𝒞 where
  Adj C D := D ⋖ C

/-- **Adjacency in a Hasse diagram is decidable.** Whether one member of a finite family of finite
sets covers another can be decided.

Source: derived here. -/
instance instDecidableRelAdjHasse [DecidableEq X] (𝒞 : Finset (Finset X)) :
    DecidableRel (hasse 𝒞).Adj :=
  fun C D => inferInstanceAs (Decidable (D ⋖ C))

/-- **The vertex of a taxon in a Hasse diagram.** In the Hasse diagram of a clustering system
$\mathscr C$, the vertex $\{x\}$ of a taxon $x$; these vertices are the leaves of the diagram.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (the paragraph before Lemma 3.38, p. 15, and the proof of Proposition 3.42,
p. 16)][hellmuth2022clustering]. -/
def hasseLeaf [Fintype X] {𝒞 : Finset (Finset X)} (h : IsClusteringSystem 𝒞) (x : X) : 𝒞 :=
  ⟨{x}, h.2.2 x⟩

/-! ### Classes of networks -/

/-- **Regular networks.** A network $N$ is *regular* if the map $v \mapsto C(v)$, where $C(v)$
is the cluster of $v$, the set of taxa whose vertex can be reached from $v$, is an isomorphism
from $N$ onto the Hasse diagram $\mathscr H[\mathscr C_N]$ of its clusters: distinct vertices
have distinct clusters, and $(u, v)$ is an arc of $N$ exactly when $C(u)$ covers $C(v)$ in
$(\mathscr C_N, \subseteq)$. The map is onto $\mathscr C_N$ by the definition of
$\mathscr C_N$.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Definition 3.41, p. 16)][hellmuth2022clustering]. -/
def IsRegularNetwork [Fintype X] (G : Digraph V) (lab : X → V) : Prop :=
  Function.Injective (descendantTaxa G lab) ∧
    ∀ a b, G.Adj a b ↔ descendantTaxa G lab b < descendantTaxa G lab a ∧
      ∀ w, descendantTaxa G lab b < descendantTaxa G lab w →
        ¬ descendantTaxa G lab w < descendantTaxa G lab a

/-- **Path-cluster comparability.** A network $N$ satisfies *(PCC)* if, for all vertices $u$ and
$v$, one of them is an ancestor of the other exactly when $C(u) \subseteq C(v)$ or
$C(v) \subseteq C(u)$, where $C(v)$ is the cluster of $v$, the set of taxa whose vertex can be
reached from $v$; every vertex is its own ancestor.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Definition 4.1, p. 18, with the ancestor order of §2, p. 4)][hellmuth2022clustering].
-/
def PathClusterComparable [Fintype X] (G : Digraph V) (lab : X → V) : Prop :=
  ∀ a b, (ReflTransGen G.Adj a b ∨ ReflTransGen G.Adj b a) ↔
    (descendantTaxa G lab a ⊆ descendantTaxa G lab b ∨
      descendantTaxa G lab b ⊆ descendantTaxa G lab a)

/-- **Shortcuts.** An arc $(u, w)$ of a directed graph is a *shortcut* if $u$ has a child
$v \neq w$ from which $w$ can be reached by a directed path.

Source: introduced here, for the shortcuts of [M. Hellmuth, D. Schaller and P. F. Stadler,
*Clustering systems of phylogenetic networks* (§2, "Directed acyclic graphs",
p. 4)][hellmuth2022clustering], which are defined there in directed acyclic graphs. -/
def IsShortcut (G : Digraph V) (a c : V) : Prop :=
  G.Adj a c ∧ ∃ b, G.Adj a b ∧ b ≠ c ∧ ReflTransGen G.Adj b c

/-- **Semi-regular networks.** A network is *semi-regular* if it has no shortcut and satisfies
(PCC) (`PathClusterComparable`).

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Definition 4.2, p. 18)][hellmuth2022clustering]. -/
def IsSemiRegular [Fintype X] (G : Digraph V) (lab : X → V) : Prop :=
  (∀ a c, ¬ IsShortcut G a c) ∧ PathClusterComparable G lab

/-- **Hybrid vertices.** A vertex with more than one parent. The other vertices, those with at
most one parent, are the tree vertices.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Definition 3.1, p. 5)][hellmuth2022clustering]. -/
def IsHybrid [Finite V] (G : Digraph V) (w : V) : Prop :=
  1 < inDegree G w

/-- **Separated networks.** A network is *separated* if every hybrid vertex has exactly one
child.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Definition 3.2, p. 5)][hellmuth2022clustering]. -/
def IsSeparated [Finite V] (G : Digraph V) : Prop :=
  ∀ w, IsHybrid G w → outDegree G w = 1

/-- **Phylogenetic networks.** A network is *phylogenetic* if no vertex has exactly one child
and at most one parent.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Definition 3.1, condition (N2), p. 5)][hellmuth2022clustering]. -/
def IsPhylogenetic [Finite V] (G : Digraph V) : Prop :=
  ∀ w, ¬ (outDegree G w = 1 ∧ inDegree G w ≤ 1)

/-- **Cluster networks.** A network $N$ is a *cluster network* if it satisfies (PCC)
(`PathClusterComparable`), and, with $C(v)$ the cluster of $v$, the set of taxa whose vertex can
be reached from $v$,

* two vertices have the same cluster exactly when they are equal or one of them is a hybrid
  vertex and the parent of the other;
* if $u$ is a child of $v$, no vertex $w$ satisfies $C(u) \subsetneq C(w) \subsetneq C(v)$;
* every hybrid vertex has exactly one child, and that child is a tree vertex.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Definition 4.18, p. 21)][hellmuth2022clustering]. -/
def IsClusterNetwork [Finite V] [Fintype X] (G : Digraph V) (lab : X → V) : Prop :=
  PathClusterComparable G lab ∧
    (∀ a b, descendantTaxa G lab a = descendantTaxa G lab b ↔
      a = b ∨ (IsHybrid G b ∧ G.Adj b a) ∨ (IsHybrid G a ∧ G.Adj a b)) ∧
    (∀ a b, G.Adj b a → ∀ w, ¬ (descendantTaxa G lab a < descendantTaxa G lab w ∧
      descendantTaxa G lab w < descendantTaxa G lab b)) ∧
    ∀ w, IsHybrid G w → outDegree G w = 1 ∧ ∀ a, G.Adj w a → inDegree G a ≤ 1

/-! ### Least-resolved networks -/

/-- **Labelled digraphs.** A finite directed graph with a labelling of the taxa $X$ by its
vertices, bundled so that operations that delete vertices can be chained.

Source: introduced here, for the operations on networks of [M. Hellmuth, D. Schaller and
P. F. Stadler, *Clustering systems of phylogenetic networks* (§3.2, p. 6)][hellmuth2022clustering].
-/
structure LabelledDigraph (X : Type u) where
  /-- The vertices. -/
  V : Type v
  /-- There are finitely many vertices. -/
  [instFintype : Fintype V]
  /-- The arcs. -/
  G : Digraph V
  /-- The vertex of each taxon. -/
  lab : X → V

attribute [instance] LabelledDigraph.instFintype

/-- **Removing an arc.** The labelled digraph obtained by deleting the arc $(u, w)$, with the
same vertices and labels.

Source: introduced here, for the shortcut removal of [M. Hellmuth, D. Schaller and
P. F. Stadler, *Clustering systems of phylogenetic networks* (Definition 3.6,
p. 6)][hellmuth2022clustering], where the arc deleted is a shortcut. -/
def LabelledDigraph.removeArc (N : LabelledDigraph.{u, v} X) (a c : N.V) :
    LabelledDigraph.{u, v} X where
  V := N.V
  G := { Adj := fun x y => N.G.Adj x y ∧ ¬ (x = a ∧ y = c) }
  lab := N.lab

/-- **Contracting an arc.** The labelled digraph obtained by merging a vertex $v'$, which is
the vertex of no taxon, into a vertex $v$: every arc $(u, v')$ is replaced by $(u, v)$ and every
arc $(v', w)$ with $w \neq v$ by $(v, w)$, an arc already present not being doubled, and then
$v'$ is deleted together with any arc $(v', v)$. The vertices of the taxa are kept.

Source: introduced here, for the operation $\mathrm{cntr}(v', v)$ of [M. Hellmuth, D. Schaller
and P. F. Stadler, *Clustering systems of phylogenetic networks* (§3.2,
p. 6)][hellmuth2022clustering], which is defined there for arcs $(v', v)$ that are not
shortcuts. -/
noncomputable def LabelledDigraph.contract (N : LabelledDigraph.{u, v} X) (a b : N.V)
    (hlab : ∀ x, N.lab x ≠ a) : LabelledDigraph.{u, v} X where
  V := {y : N.V // y ≠ a}
  instFintype := Fintype.ofFinite _
  G := { Adj := fun y z => N.G.Adj y.1 z.1 ∨ (N.G.Adj y.1 a ∧ z.1 = b) ∨
    (y.1 = b ∧ N.G.Adj a z.1 ∧ z.1 ≠ b) }
  lab x := ⟨N.lab x, hlab x⟩

/-- **Reduction steps.** A labelled digraph $N'$ is obtained from $N$ by one reduction step if it
is obtained by removing a shortcut of $N$, or by contracting an arc $(v', v)$ of $N$ that is not
a shortcut, where $v'$ is not the vertex of a taxon.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Definition 3.6, p. 6)][hellmuth2022clustering], where the taxa are vertices of the
network; here a contraction never deletes the vertex of a taxon. -/
inductive ReductionStep : LabelledDigraph.{u, v} X → LabelledDigraph.{u, v} X → Prop
  /-- Removing a shortcut. -/
  | removeShortcut (N : LabelledDigraph.{u, v} X) (a c : N.V) :
      IsShortcut N.G a c → ReductionStep N (N.removeArc a c)
  /-- Contracting an arc that is not a shortcut and does not start at the vertex of a taxon. -/
  | contract (N : LabelledDigraph.{u, v} X) (a b : N.V) (hlab : ∀ x, N.lab x ≠ a) :
      N.G.Adj a b → ¬ IsShortcut N.G a b → ReductionStep N (N.contract a b hlab)

open Classical in
/-- **Least-resolved networks.** A network $N$ is *least-resolved* if no network with the same
clusters as $N$ is obtained from $N$ by a nonempty series of reduction steps (`ReductionStep`):
shortcut removals, and contractions of arcs $(v', v)$ that are not shortcuts, in which $v'$ is not
the vertex of a taxon.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Definition 3.6, p. 6)][hellmuth2022clustering]. -/
def IsLeastResolved [Fintype V] [Fintype X] [DecidableEq X] (G : Digraph V) (lab : X → V) :
    Prop :=
  ¬ ∃ N' : LabelledDigraph.{u, v} X,
    TransGen ReductionStep ({ V := V, G := G, lab := lab } : LabelledDigraph.{u, v} X) N' ∧
      IsNetwork N'.G N'.lab ∧ clusters N'.G N'.lab = clusters G lab

/-! ### Expansion of hybrid vertices -/

/-- **Expanding every hybrid vertex.** The directed graph obtained from $G$ by applying
$\mathrm{expd}(w)$ to every hybrid vertex $w$: a new vertex $w'$ is created, every arc $(u, w)$
is replaced by $(u, w')$, and the arc $(w', w)$ is added. Its vertices are those of $G$
(`Sum.inl`) and one new vertex for each hybrid vertex of $G$ (`Sum.inr`).

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (§3.2, p. 6, and §4.2, p. 21)][hellmuth2022clustering]: the operation
$\mathrm{expd}(v)$ of §3.2, applied to all hybrid vertices as in §4.2. -/
def expandHybrids [Finite V] (G : Digraph V) : Digraph (V ⊕ {w : V // IsHybrid G w}) where
  Adj y z := match y, z with
    | .inl a, .inl b => G.Adj a b ∧ ¬ IsHybrid G b
    | .inl a, .inr b => G.Adj a b.1
    | .inr a, .inl b => a.1 = b
    | .inr _, .inr _ => False

/-! ### Closed clustering systems and lca-networks -/

/-- **Closed clustering systems.** A family $\mathscr C$ of sets is *closed* if the
intersection of any two members of $\mathscr C$ that meet is again a member of $\mathscr C$.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Definition 3.31 and Lemma 3.32, p. 13)][hellmuth2022clustering], which defines
closed clustering systems through a closure operator and shows in Lemma 3.32 that, for
clustering systems, this is equivalent to the condition used here. -/
def IsIntersectionClosed [DecidableEq X] (𝒞 : Finset (Finset X)) : Prop :=
  ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, (A ∩ B).Nonempty → A ∩ B ∈ 𝒞

/-- **Least common ancestors.** A vertex $v$ is a *least common ancestor* of a set $A$ of taxa
if every taxon of $A$ can be reached from $v$, that is $A \subseteq C(v)$, and no other vertex
that can be reached from $v$ has this property.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Definition 6.1 and Observation 6.4, p. 28)][hellmuth2022clustering]. -/
def IsLca [Fintype X] (G : Digraph V) (lab : X → V) (A : Finset X) (w : V) : Prop :=
  A ⊆ descendantTaxa G lab w ∧
    ∀ y, ReflTransGen G.Adj w y → A ⊆ descendantTaxa G lab y → y = w

/-- **Lca-networks.** A network is an *lca-network* if every nonempty set of taxa has exactly
one least common ancestor.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Definition 6.14, p. 30)][hellmuth2022clustering]. -/
def IsLcaNetwork [Fintype X] (G : Digraph V) (lab : X → V) : Prop :=
  ∀ A : Finset X, A.Nonempty → ∃! w, IsLca G lab A w

/-! ### Clusters of networks -/

section Clusters

variable [Fintype X]

/-- **Clusters shrink along paths.** In a directed graph with taxa labelling vertices, if a
vertex $w$ can be reached from a vertex $v$ by a directed path, possibly of length $0$, then
$C(w) \subseteq C(v)$, where $C(v)$ is the cluster of $v$, the set of taxa whose vertex can be
reached from $v$.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Lemma 3.33, p. 13)][hellmuth2022clustering], stated there for networks. -/
theorem descendantTaxa_subset_of_reflTransGen {G : Digraph V} {lab : X → V} {a b : V}
    (h : ReflTransGen G.Adj a b) : descendantTaxa G lab b ⊆ descendantTaxa G lab a := by
  intro x hx
  simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact h.trans hx

/-- **The cluster of a taxon.** In a directed graph with an injective labelling of the taxa by
vertices, if the vertex of a taxon $x$ has no child, then its cluster, the set of taxa whose vertex
can be reached from it, is $\{x\}$.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (the proof of Lemma 3.29, p. 13)][hellmuth2022clustering], where the taxa are the
leaves of a network. -/
theorem descendantTaxa_lab {G : Digraph V} {lab : X → V} (hinj : Function.Injective lab)
    {x : X} (hx : ∀ w, ¬ G.Adj (lab x) w) : descendantTaxa G lab (lab x) = {x} := by
  ext y
  simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro hy
    rcases hy.cases_head with heq | ⟨w, hw, -⟩
    · exact (hinj heq).symm
    · exact absurd hw (hx w)
  · rintro rfl
    exact ReflTransGen.refl

/-- **Least common ancestors below a common ancestor.** In a finite acyclic directed graph with
taxa labelling vertices, if every taxon of a set $A$ can be reached from a vertex $v$, then some
vertex that can be reached from $v$, possibly $v$ itself, is a least common ancestor of $A$
(`IsLca`).

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (the proof of Observation 6.2, p. 28)][hellmuth2022clustering], where it is used in
networks. -/
theorem exists_isLca_of_subset [Finite V] {G : Digraph V} {lab : X → V}
    (hG : G.IsAcyclic) {A : Finset X} {a : V} (ha : A ⊆ descendantTaxa G lab a) :
    ∃ z, ReflTransGen G.Adj a z ∧ IsLca G lab A z := by
  classical
  have := Fintype.ofFinite V
  let S := Finset.univ.filter fun z => ReflTransGen G.Adj a z ∧ A ⊆ descendantTaxa G lab z
  let desc : V → ℕ := fun z => (Finset.univ.filter fun y => ReflTransGen G.Adj z y).card
  obtain ⟨z, hzS, hmin⟩ := S.exists_min_image desc
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ReflTransGen.refl, ha⟩⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hzS hmin
  refine ⟨z, hzS.1, hzS.2, fun y hzy hy => ?_⟩
  by_contra hne
  have hle : desc z ≤ desc y := hmin y ⟨hzS.1.trans hzy, hy⟩
  have hsub : (Finset.univ.filter fun b => ReflTransGen G.Adj y b) ⊆
      Finset.univ.filter fun b => ReflTransGen G.Adj z b := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hzy.trans hb
  have hlt : desc y < desc z := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨z, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ReflTransGen.refl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hyz
      rcases reflTransGen_iff_eq_or_transGen.mp hzy with h | h
      · exact hne h
      · exact hG z (h.trans_left hyz)
  omega

/-- **Clusters are nonempty.** In a finite acyclic directed graph with taxa labelling vertices, in
which every vertex without a child is the vertex of a taxon, the cluster of every vertex, the set
of taxa whose vertex can be reached from it, is nonempty.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (the proof of Lemma 3.29, p. 13)][hellmuth2022clustering], stated there for
networks. -/
theorem descendantTaxa_nonempty [Finite V] {G : Digraph V} {lab : X → V} (hG : G.IsAcyclic)
    (hleaf : ∀ w, (∀ c, ¬ G.Adj w c) → w ∈ Set.range lab) (v : V) :
    (descendantTaxa G lab v).Nonempty := by
  obtain ⟨z, hvz, -, hz⟩ :=
    exists_isLca_of_subset (lab := lab) hG (Finset.empty_subset (descendantTaxa G lab v))
  obtain ⟨x, rfl⟩ := hleaf z fun c hc => by
    have hcz : c = z := hz c (ReflTransGen.single hc) (Finset.empty_subset _)
    rw [hcz] at hc
    exact hG _ (TransGen.single hc)
  refine ⟨x, descendantTaxa_subset_of_reflTransGen hvz ?_⟩
  simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ReflTransGen.refl

omit [Fintype X] in
/-- **The root is an ancestor of every vertex.** In a network, every vertex can be reached from
the root, its vertex without a parent, by a directed path, possibly of length $0$.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (the remarks after Definition 3.1, p. 5)][hellmuth2022clustering]. -/
theorem IsNetwork.reflTransGen_of_mem_roots [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {lab : X → V} (hN : IsNetwork G lab) {r : V} (hr : r ∈ G.roots) (w : V) :
    ReflTransGen G.Adj r w := by
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hN.2.1
  have hroot : ∀ y, y ∈ G.roots → y = s := fun y hy => by
    rw [hs] at hy
    exact Finset.mem_singleton.mp hy
  refine (Digraph.isAcyclic_iff_wellFounded.mp hN.1).induction w fun w ih => ?_
  by_cases hw : w ∈ G.roots
  · obtain rfl := (hroot w hw).trans (hroot r hr).symm
    exact ReflTransGen.refl
  · obtain ⟨u, hu⟩ := not_forall_not.mp fun h => hw (Digraph.mem_roots.mpr h)
    exact (ih u hu).tail hu

/-- **The cluster of the root.** In a network on $X$, the cluster of the root, the set of taxa
whose vertex can be reached from it, is $X$.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (the proof of Lemma 3.29, p. 13)][hellmuth2022clustering]. -/
theorem IsNetwork.descendantTaxa_of_mem_roots [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {lab : X → V} (hN : IsNetwork G lab) {r : V} (hr : r ∈ G.roots) :
    descendantTaxa G lab r = Finset.univ := by
  ext x
  simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact hN.reflTransGen_of_mem_roots hr (lab x)

/-- **The clusters of a network form a clustering system.** For every network $N$ on $X$, the
family $\mathscr C_N$ of the clusters of its vertices is a clustering system on $X$: it does not
contain $\emptyset$, and it contains $X$ and $\{x\}$ for every $x \in X$.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Lemma 3.29, p. 13)][hellmuth2022clustering]. -/
theorem isClusteringSystem_clusters [Fintype V] [DecidableEq X] {G : Digraph V}
    [DecidableRel G.Adj] {lab : X → V} (hN : IsNetwork G lab) :
    IsClusteringSystem (clusters G lab) := by
  have hleaf : ∀ w, (∀ c, ¬ G.Adj w c) → w ∈ Set.range lab := fun w hw =>
    (hN.2.2.2 w).mp (Digraph.mem_leaves.mpr hw)
  refine ⟨fun h => ?_, ?_, fun x => ?_⟩
  · obtain ⟨v, -, hv⟩ := Finset.mem_image.mp h
    exact (descendantTaxa_nonempty hN.1 hleaf v).ne_empty hv
  · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hN.2.1
    have hmem : r ∈ G.roots := by
      rw [hr]
      exact Finset.mem_singleton_self r
    rw [← hN.descendantTaxa_of_mem_roots hmem]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
  · rw [← descendantTaxa_lab hN.2.2.1 (Digraph.mem_leaves.mp ((hN.2.2.2 _).mpr ⟨x, rfl⟩))]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

end Clusters

/-! ### The Hasse diagram -/

section Hasse

variable {𝒞 : Finset (Finset X)}

private theorem hasse_adj {C D : 𝒞} : (hasse 𝒞).Adj C D ↔ D ⋖ C :=
  Iff.rfl

/-- **Paths in a Hasse diagram.** In the Hasse diagram of a family $\mathscr C$ of finite sets, a
vertex $D$ can be reached from a vertex $C$ by a directed path of positive length if and only if
$D \subsetneq C$.

Source: derived here. -/
theorem transGen_hasse_iff {C D : 𝒞} : TransGen (hasse 𝒞).Adj C D ↔ D < C := by
  classical
  let := Fintype.toLocallyFiniteOrder (α := 𝒞)
  exact (lt_iff_transGen_covBy.trans transGen_swap.symm).symm

/-- **Reachability in a Hasse diagram.** In the Hasse diagram of a family $\mathscr C$ of finite
sets, a vertex $D$ can be reached from a vertex $C$ by a directed path, possibly of length $0$, if
and only if $D \subseteq C$.

Source: derived here. -/
theorem reflTransGen_hasse_iff {C D : 𝒞} : ReflTransGen (hasse 𝒞).Adj C D ↔ D ≤ C := by
  classical
  let := Fintype.toLocallyFiniteOrder (α := 𝒞)
  exact (le_iff_reflTransGen_covBy.trans reflTransGen_swap.symm).symm

/-- **The clusters of a Hasse diagram.** In the Hasse diagram of a clustering system
$\mathscr C$ on $X$, with the vertex $\{x\}$ for each taxon $x$, the cluster of the vertex $C$, the
set of taxa whose vertex can be reached from it, is $C$ itself.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (the proof of Proposition 3.42, p. 16)][hellmuth2022clustering]. -/
theorem descendantTaxa_hasse [Fintype X] (h : IsClusteringSystem 𝒞) (C : 𝒞) :
    descendantTaxa (hasse 𝒞) (hasseLeaf h) C = C.1 := by
  ext x
  simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and,
    reflTransGen_hasse_iff]
  exact Finset.singleton_subset_iff

/-- **The clustering system of a Hasse diagram.** In the Hasse diagram of a clustering system
$\mathscr C$ on $X$, with the vertex $\{x\}$ for each taxon $x$, the clusters of the vertices form
$\mathscr C$.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (the proof of Proposition 3.42, p. 16)][hellmuth2022clustering]. -/
theorem clusters_hasse [Fintype X] [DecidableEq X] (h : IsClusteringSystem 𝒞) :
    clusters (hasse 𝒞) (hasseLeaf h) = 𝒞 := by
  ext A
  simp only [clusters, Finset.mem_image, Finset.mem_univ, true_and, descendantTaxa_hasse]
  exact ⟨fun ⟨C, hC⟩ => hC ▸ C.2, fun hA => ⟨⟨A, hA⟩, rfl⟩⟩

/-- **The Hasse diagram of a clustering system is a network.** The Hasse diagram of a clustering
system $\mathscr C$ on $X$, with the vertex $\{x\}$ for each taxon $x$, is a network on $X$: it is
acyclic, its only vertex without a parent is $X$, and its vertices without children are the
singletons $\{x\}$.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Lemma 3.39, p. 15)][hellmuth2022clustering]. -/
theorem isNetwork_hasse [Fintype X] [DecidableEq X] (h : IsClusteringSystem 𝒞) :
    IsNetwork (hasse 𝒞) (hasseLeaf h) := by
  refine ⟨fun C hC => lt_irrefl C (transGen_hasse_iff.mp hC), ?_, ?_, ?_⟩
  · rw [Finset.card_eq_one]
    refine ⟨⟨Finset.univ, h.2.1⟩, ?_⟩
    ext C
    simp only [Finset.mem_singleton, Digraph.mem_roots, hasse_adj]
    constructor
    · intro hC
      by_contra hne
      have hlt : C < ⟨Finset.univ, h.2.1⟩ :=
        lt_of_le_of_ne (Subtype.coe_le_coe.mp (Finset.subset_univ _)) hne
      obtain ⟨E, hCE, -⟩ := exists_covBy_le_of_lt hlt
      exact hC E hCE
    · rintro rfl E hE
      exact lt_irrefl _ (hE.lt.trans_le (Subtype.coe_le_coe.mp (Finset.subset_univ E.1)))
  · intro x y hxy
    exact Finset.singleton_injective (congrArg Subtype.val hxy)
  · intro C
    simp only [Digraph.mem_leaves, hasse_adj, Set.mem_range]
    constructor
    · intro hC
      obtain ⟨x, hx⟩ : C.1.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun he => h.1 (he ▸ C.2)
      refine ⟨x, Subtype.ext ?_⟩
      by_contra hne
      have hlt : hasseLeaf h x < C :=
        lt_of_le_of_ne (Subtype.coe_le_coe.mp (Finset.singleton_subset_iff.mpr hx))
          fun heq => hne (congrArg Subtype.val heq)
      obtain ⟨E, -, hEC⟩ := exists_le_covBy_of_lt hlt
      exact hC E hEC
    · rintro ⟨x, rfl⟩ D hD
      have hsub : D.1 ⊂ {x} := Subtype.coe_lt_coe.mpr hD.lt
      exact h.1 (Finset.ssubset_singleton_iff.mp hsub ▸ D.2)

/-- **The Hasse diagram of a clustering system is regular.** The Hasse diagram of a clustering
system $\mathscr C$ on $X$, with the vertex $\{x\}$ for each taxon $x$, satisfies the condition of
regularity (`IsRegularNetwork`): distinct vertices have distinct clusters, and the arcs join the
clusters that cover one another.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (the proof of Proposition 3.42, p. 16)][hellmuth2022clustering]. -/
theorem isRegularNetwork_hasse [Fintype X] (h : IsClusteringSystem 𝒞) :
    IsRegularNetwork (hasse 𝒞) (hasseLeaf h) := by
  refine ⟨fun C D hCD => Subtype.ext (by simpa only [descendantTaxa_hasse] using hCD),
    fun C D => ?_⟩
  simp only [descendantTaxa_hasse]
  exact Iff.rfl

private theorem iso_hasse_of_isRegularNetwork [Fintype X] [DecidableEq X]
    (h : IsClusteringSystem 𝒞) [Fintype V] {G : Digraph V} [DecidableRel G.Adj] {lab : X → V}
    (hN : IsNetwork G lab) (hR : IsRegularNetwork G lab) (hC : clusters G lab = 𝒞) :
    ∃ e : V ≃ 𝒞, (∀ a b, G.Adj a b ↔ (hasse 𝒞).Adj (e a) (e b)) ∧
      ∀ x, e (lab x) = hasseLeaf h x := by
  have mem : ∀ w, descendantTaxa G lab w ∈ 𝒞 := fun w =>
    hC ▸ Finset.mem_image_of_mem _ (Finset.mem_univ w)
  let f : V → 𝒞 := fun w => ⟨descendantTaxa G lab w, mem w⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => hR.1 (congrArg Subtype.val hab), fun C => ?_⟩
    have hmem : C.1 ∈ clusters G lab := hC ▸ C.2
    obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hmem
    exact ⟨w, Subtype.ext hw⟩
  refine ⟨Equiv.ofBijective f hf, fun a b => ?_, fun x => Subtype.ext
    (descendantTaxa_lab hN.2.2.1 (Digraph.mem_leaves.mp ((hN.2.2.2 _).mpr ⟨x, rfl⟩)))⟩
  rw [hR.2 a b]
  change _ ↔ f b ⋖ f a
  constructor
  · rintro ⟨hlt, hno⟩
    refine ⟨hlt, fun c hbc hca => ?_⟩
    obtain ⟨w, rfl⟩ := hf.2 c
    exact hno w hbc hca
  · rintro ⟨hlt, hno⟩
    exact ⟨hlt, fun w hbw hwa => hno (c := f w) hbw hwa⟩

/-- **The Hasse diagram is the unique regular network of a clustering system.** Let
$\mathscr C$ be a clustering system on $X$. Its Hasse diagram $\mathscr H[\mathscr C]$, with the
vertex $\{x\}$ for each taxon $x$, is a network on $X$ whose clustering system is $\mathscr C$,
and it is regular. Every regular network $N$ on $X$ with $\mathscr C_N = \mathscr C$ is
isomorphic to it by an isomorphism that maps the vertex of each taxon $x$ to $\{x\}$.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Proposition 3.42 and its proof, p. 16)][hellmuth2022clustering]. -/
theorem hasse_isRegularNetwork_and_unique [Fintype X] [DecidableEq X]
    (h : IsClusteringSystem 𝒞) :
    (IsNetwork (hasse 𝒞) (hasseLeaf h) ∧ clusters (hasse 𝒞) (hasseLeaf h) = 𝒞 ∧
      IsRegularNetwork (hasse 𝒞) (hasseLeaf h)) ∧
    ∀ {W : Type v} [Fintype W] (G : Digraph W) [DecidableRel G.Adj] (lab : X → W),
      IsNetwork G lab → IsRegularNetwork G lab → clusters G lab = 𝒞 →
        ∃ e : W ≃ 𝒞, (∀ a b, G.Adj a b ↔ (hasse 𝒞).Adj (e a) (e b)) ∧
          ∀ x, e (lab x) = hasseLeaf h x := by
  refine ⟨⟨isNetwork_hasse h, clusters_hasse h, isRegularNetwork_hasse h⟩, ?_⟩
  intro W _ G _ lab hN hR hC
  exact iso_hasse_of_isRegularNetwork h hN hR hC

end Hasse

/-! ### Closed clustering systems -/

section Lca

variable [Fintype X] [DecidableEq X]

/-- **Least common ancestors in the Hasse diagram of a closed clustering system.** If a
clustering system $\mathscr C$ on $X$ is closed, then in its Hasse diagram, with the vertex
$\{x\}$ for each taxon $x$, every nonempty set of taxa has exactly one least common ancestor.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Proposition 6.21, p. 31)][hellmuth2022clustering]. -/
theorem isLcaNetwork_hasse {𝒞 : Finset (Finset X)} (h : IsClusteringSystem 𝒞)
    (hcl : IsIntersectionClosed 𝒞) : IsLcaNetwork (hasse 𝒞) (hasseLeaf h) := by
  intro A hA
  set 𝒟 := 𝒞.filter fun E => A ⊆ E
  have h𝒟 : 𝒟.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨h.2.1, Finset.subset_univ A⟩⟩
  have hM : 𝒟.inf' h𝒟 id ∈ 𝒞 ∧ A ⊆ 𝒟.inf' h𝒟 id := by
    refine Finset.inf'_induction h𝒟 id (p := fun E => E ∈ 𝒞 ∧ A ⊆ E) ?_ ?_
    · rintro E ⟨hE, hAE⟩ F ⟨hF, hAF⟩
      obtain ⟨x, hx⟩ := hA
      exact ⟨hcl E hE F hF ⟨x, Finset.mem_inter.mpr ⟨hAE hx, hAF hx⟩⟩,
        Finset.subset_inter hAE hAF⟩
    · intro E hE
      exact Finset.mem_filter.mp hE
  have hle : ∀ E ∈ 𝒞, A ⊆ E → 𝒟.inf' h𝒟 id ⊆ E := fun E hE hAE =>
    Finset.inf'_le id (Finset.mem_filter.mpr ⟨hE, hAE⟩)
  let m : 𝒞 := ⟨_, hM.1⟩
  have hlca : IsLca (hasse 𝒞) (hasseLeaf h) A m := by
    refine ⟨by rw [descendantTaxa_hasse]; exact hM.2, fun w hmw hAw => ?_⟩
    rw [reflTransGen_hasse_iff] at hmw
    rw [descendantTaxa_hasse] at hAw
    exact le_antisymm hmw (Subtype.coe_le_coe.mp (hle w.1 w.2 hAw))
  refine ⟨m, hlca, fun w hw => ?_⟩
  have hAw : A ⊆ w.1 := by simpa only [descendantTaxa_hasse] using hw.1
  exact (hw.2 m (reflTransGen_hasse_iff.mpr (Subtype.coe_le_coe.mp (hle w.1 w.2 hAw)))
    hlca.1).symm

/-- **Closed clustering systems are those of lca-networks.** A clustering system $\mathscr C$ on
$X$ is closed if and only if it is the clustering system of some lca-network on $X$. If it is
closed, every nonempty set of taxa has exactly one least common ancestor in its Hasse diagram
$\mathscr H[\mathscr C]$.

Source: [M. Hellmuth, D. Schaller and P. F. Stadler, *Clustering systems of phylogenetic
networks* (Proposition 6.21, p. 31)][hellmuth2022clustering]. -/
theorem isIntersectionClosed_iff_exists_isLcaNetwork {𝒞 : Finset (Finset X)}
    (h : IsClusteringSystem 𝒞) :
    (IsIntersectionClosed 𝒞 ↔ ∃ (W : Type u) (_ : Fintype W) (G : Digraph W)
        (_ : DecidableRel G.Adj) (lab : X → W),
        IsNetwork G lab ∧ IsLcaNetwork G lab ∧ clusters G lab = 𝒞) ∧
      (IsIntersectionClosed 𝒞 → IsLcaNetwork (hasse 𝒞) (hasseLeaf h)) := by
  refine ⟨⟨fun hcl => ⟨𝒞, inferInstance, hasse 𝒞, inferInstance, hasseLeaf h,
    isNetwork_hasse h, isLcaNetwork_hasse h hcl, clusters_hasse h⟩, ?_⟩, isLcaNetwork_hasse h⟩
  rintro ⟨W, _, G, _, lab, hN, hL, rfl⟩ A hA B hB hAB
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨w, hw, hwu⟩ := hL _ hAB
  obtain ⟨z₁, haz, hz₁⟩ := exists_isLca_of_subset hN.1
    (Finset.inter_subset_left : _ ⊆ descendantTaxa G lab a)
  obtain ⟨z₂, hbz, hz₂⟩ := exists_isLca_of_subset hN.1
    (Finset.inter_subset_right : _ ⊆ descendantTaxa G lab b)
  rw [hwu z₁ hz₁] at haz
  rw [hwu z₂ hz₂] at hbz
  have heq : descendantTaxa G lab w = descendantTaxa G lab a ∩ descendantTaxa G lab b :=
    Finset.Subset.antisymm (Finset.subset_inter (descendantTaxa_subset_of_reflTransGen haz)
      (descendantTaxa_subset_of_reflTransGen hbz)) hw.1
  rw [← heq]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ w)

end Lca

end Domains.Biology.Phylogenetics.ClusteringSystems
