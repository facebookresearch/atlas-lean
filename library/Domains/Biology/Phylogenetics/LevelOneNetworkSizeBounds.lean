/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-!
# Size bounds for binary level-1 networks

A binary phylogenetic network $N$ with root $r$ is a finite directed acyclic graph in which every
vertex is reachable from $r$, the root has in-degree $0$ and out-degree $2$, and every other vertex
is a leaf (in-degree $1$, out-degree $0$), a tree vertex (in-degree $1$, out-degree $2$) or a
reticulation (in-degree $2$, out-degree $1$); these are the networks of
`Domains.Biology.Phylogenetics.FewReticulationNetworkCounts`, with unlabelled leaves. The network
is *level-1* when every biconnected component (maximal biconnected subgraph) of its underlying
undirected graph $U(N)$ contains at most one reticulation. Following Gambette, Huber and Kelk
(§2), every cycle of $U(N)$ is also required to have at least four vertices. A non-trivial
biconnected component is a *gall*; $g(N)$ is the number of galls and $c_N$ the number of
non-trivial cut arcs, the arcs whose deletion disconnects $U(N)$ and whose head is not a leaf.

For such a network with $n$ leaves we prove the two counting results of Section 3 of the source:
if $N$ has a reticulation then $n \ge 3$, $2n + 1 \le |V| \le 3n - 2$ and
$2n + 1 \le |A| \le 3.5\,(n - 1)$, with $|V| = |A| = 7$ and $N$ simple when $n = 3$ (§2 and
Lemma 3.1); and in all cases $g(N) \le n - c_N - 2$, with equality when $N$ has no reticulation
or every gall has exactly three outgoing arcs (Theorem 3.2). The count
$|\mathcal S(N)^-| = 3n - 4 - c_N$ of the softwired clusters, where
$\mathcal S(N)^- = \mathcal S(N) \setminus \{X\}$ for the leaf set $X$ (Theorem 4.1), and the
absence of a similar count for triplets (Proposition 4.2) are stated in
`WantedExt.Biology.Phylogenetics.LevelOneNetworkSizeBoundsWanted`, over the softwired cluster
system and the consistent triplets defined here.

## Main definitions

* `IsBiconnected`, `IsGall`, `IsLevel`: biconnected subgraphs of the underlying graph, galls and
  level-$k$ networks;
* `IsLevelOneNetwork`, `IsProperLevelOneNetwork`: the binary level-1 networks of the source, all
  of whose underlying cycles have at least four vertices, and the proper ones;
* `gallCount`, `IsCutArc`, `nontrivialCutArcCount`, `outgoingArcCount`, `IsSimpleNetwork`: $g(N)$,
  cut arcs, $c_N$, the outgoing arcs of a gall and simple networks;
* `IsDisplayedSubdivision`, `softwiredClusters`: the rooted subgraphs of a network that stand
  for its displayed trees, and the softwired cluster system $\mathcal S(N)$ built from them;
* `IsConsistentTriplet`, `tripletCount`: the triplets consistent with a network and their number
  $|\mathcal R(N)|$.

## Main results

* `card_vertices_and_arcs_bounds`: the vertex and arc bounds for proper binary level-1 networks
  (Lemma 3.1 of the source).
* `gallCount_bound`: the bound $g(N) \le n - c_N - 2$ and its equality cases (Theorem 3.2 of the
  source).

## Implementation notes

A displayed tree is represented by a subgraph $T$ of the network on a vertex set $W$: $W$
contains the leaves, $T$ is rooted at a vertex of out-degree at least two, every other vertex of
$W$ has one parent in $T$, and only leaves have no child in $T$. The source calls a phylogenetic
tree displayed when some subgraph of the network is a subdivision of it (§3). The softwired
clusters are taken to be the sets of leaves reachable in $T$ from the vertices of $W$.

## References

* [P. Gambette, K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1 phylogenetic
  networks from triplets and clusters*][gambette2017level1].
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.LevelOneNetworkSizeBounds

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Digraph.SecondNeighborhood (outDegree)
open SimpleGraph

variable {V : Type*}

/-- **Biconnected subgraph of the underlying graph of a directed graph.** Let $N$ be a directed
graph on a vertex set $V$ and $U(N)$ its underlying undirected graph, in which distinct vertices
$u$ and $v$ are adjacent when $(u, v)$ or $(v, u)$ is an arc of $N$. A subgraph $H$ of $U(N)$ is
biconnected if it is connected and, for every vertex $v$ of $H$, the graph $H - v$ obtained from
$H$ by deleting $v$ and its edges is connected; here a connected graph has at least one vertex.

Source: [P. Gambette, K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1
phylogenetic networks from triplets and clusters* (§2)][gambette2017level1], where it is defined for
undirected graphs, all graphs there having nonempty sets of vertices and of edges. -/
def IsBiconnected {G : Digraph V} (H : G.toSimpleGraphInclusive.Subgraph) : Prop :=
  H.Connected ∧ ∀ v ∈ H.verts, (H.deleteVerts {v}).Connected

/-- **Gall of a directed graph.** Let $N$ be a directed graph and $U(N)$ its underlying undirected
graph, in which distinct vertices $u$ and $v$ are adjacent when $(u, v)$ or $(v, u)$ is an arc of
$N$. A biconnected component of $U(N)$ is a subgraph $C$ of $U(N)$ that is biconnected (connected,
and connected after deleting any one of its vertices with its edges) and contained in no other
biconnected subgraph. A gall of $N$ is a biconnected component of $U(N)$ with finitely many
edges, more than one.

Source: introduced here for every directed graph, for the galls of [P. Gambette, K. T. Huber and
S. Kelk, *On the challenge of reconstructing level-1 phylogenetic networks from triplets and
clusters* (§2)][gambette2017level1], which are defined there for proper level-1 networks as their
non-trivial biconnected components (those with more than one edge) with the arcs of $N$ restored. -/
def IsGall (G : Digraph V) (C : G.toSimpleGraphInclusive.Subgraph) : Prop :=
  Maximal IsBiconnected C ∧ 1 < C.edgeSet.ncard

/-- **Level-$k$ directed graph.** Let $k$ be a natural number and $N$ a directed graph on a finite
vertex set, with underlying undirected graph $U(N)$ (distinct $u$ and $v$ adjacent when $(u, v)$ or
$(v, u)$ is an arc). $N$ is level-$k$ if every biconnected component of $U(N)$, that is, every
biconnected subgraph (connected, and connected after deleting any one of its vertices) contained in
no other one, contains at most $k$ reticulations, the vertices of in-degree two in $N$.

Source: introduced here for every directed graph on a finite vertex set, for the level-$k$ networks
of [P. Gambette, K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1 phylogenetic
networks from triplets and clusters* (§2)][gambette2017level1], which are defined there for binary
phylogenetic networks, counting their hybrid vertices: those of in-degree two. -/
def IsLevel [Finite V] (k : ℕ) (G : Digraph V) : Prop :=
  ∀ B : G.toSimpleGraphInclusive.Subgraph, Maximal IsBiconnected B →
    {v | v ∈ B.verts ∧ IsReticulation G v}.ncard ≤ k

/-- **Binary level-1 network.** A directed graph $N$ on a finite vertex set, with a vertex $r$, is
a binary level-1 network with root $r$ if:

* it is a binary phylogenetic network with root $r$: it is acyclic, every vertex is reachable from
  $r$ by a directed path, $r$ has in-degree $0$ and out-degree $2$, and every other vertex is a
  leaf (in-degree $1$, out-degree $0$), a tree vertex (in-degree $1$, out-degree $2$) or a
  reticulation (in-degree $2$, out-degree $1$); there are no parallel arcs (arcs form a
  relation);
* it is level-1: every biconnected component of its underlying undirected graph $U(N)$ (a
  biconnected subgraph, connected and connected after deleting any one of its vertices, contained
  in no other one) contains at most one reticulation;
* every cycle of $U(N)$ has at least four vertices.

Its leaves are not labelled.

Source: [P. Gambette, K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1
phylogenetic networks from triplets and clusters* (§2)][gambette2017level1], whose class
$\mathcal L_1(n)$ consists of these networks with $n \ge 2$ leaves, labelled by an $n$-element set
$X$. -/
def IsLevelOneNetwork [Finite V] (G : Digraph V) (r : V) : Prop :=
  IsNetwork G r ∧ IsLevel 1 G ∧
    ∀ (v : V) (c : G.toSimpleGraphInclusive.Walk v v), c.IsCycle → 4 ≤ c.length

/-- **Proper binary level-1 network.** A directed graph $N$ on a finite vertex set, with a vertex
$r$, is a proper binary level-1 network with root $r$ if it is a binary level-1 network with root
$r$ (a binary phylogenetic network, level-1, every cycle of its underlying undirected graph having
at least four vertices) that is not level-0: some biconnected component of its underlying
undirected graph contains a reticulation, a vertex of in-degree two.

Source: [P. Gambette, K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1
phylogenetic networks from triplets and clusters* (§2 and §3.1)][gambette2017level1], whose class
$\mathcal L_1(n)^-$, for $n \ge 3$, consists of these networks with $n$ leaves. -/
def IsProperLevelOneNetwork [Finite V] (G : Digraph V) (r : V) : Prop :=
  IsLevelOneNetwork G r ∧ ¬ IsLevel 0 G

/-- **Number of galls** $g(N)$. The number of galls of a directed graph $N$, its biconnected
components with finitely many edges, more than one ($0$ if there were infinitely many galls).

Source: introduced here for every directed graph, for the number $g(N)$ of galls of [P. Gambette,
K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1 phylogenetic networks from
triplets and clusters* (§3)][gambette2017level1], defined there for level-1 networks. -/
noncomputable def gallCount (G : Digraph V) : ℕ :=
  Nat.card {C : G.toSimpleGraphInclusive.Subgraph // IsGall G C}

/-- **Cut arc.** An arc $(u, v)$ of a directed graph $N$ is a cut arc if the directed graph
obtained from $N$ by deleting this arc has a disconnected underlying undirected graph (distinct
vertices adjacent when an arc joins them in either direction).

Source: introduced here for every directed graph, for the cut arcs of [P. Gambette, K. T. Huber and
S. Kelk, *On the challenge of reconstructing level-1 phylogenetic networks from triplets and
clusters* (§3.2)][gambette2017level1], defined there for rooted directed acyclic graphs. -/
def IsCutArc (G : Digraph V) (u v : V) : Prop :=
  G.Adj u v ∧
    ¬ ({ Adj := fun a b => G.Adj a b ∧ ¬ (a = u ∧ b = v) } :
      Digraph V).toSimpleGraphInclusive.Connected

/-- **Number of non-trivial cut arcs** $c_N$. The number of cut arcs $(u, v)$ of a directed graph
$N$ whose head $v$ has finitely many outgoing arcs, at least one ($0$ if there were infinitely
many such cut arcs). A cut arc is an arc whose deletion leaves a disconnected underlying
undirected graph.

Source: introduced here for every directed graph, for the number $c_N$ of non-trivial cut arcs of
[P. Gambette, K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1 phylogenetic
networks from triplets and clusters* (§3.2)][gambette2017level1], defined there for level-1
networks, whose cut arcs are trivial when their head is a leaf. -/
noncomputable def nontrivialCutArcCount (G : Digraph V) : ℕ :=
  Nat.card {a : V × V // IsCutArc G a.1 a.2 ∧ outDegree G a.2 ≠ 0}

/-- **Number of outgoing arcs of a subgraph.** For a directed graph $N$ and a subgraph $C$ of its
underlying undirected graph, the number of arcs of $N$ whose tail is a vertex of $C$ and whose head
is not ($0$ if there were infinitely many).

Source: introduced here for every subgraph of the underlying undirected graph, for the outgoing arcs
of a gall of a level-1 network of [P. Gambette, K. T. Huber and S. Kelk, *On the challenge of
reconstructing level-1 phylogenetic networks from triplets and clusters*
(§3.2)][gambette2017level1]. -/
noncomputable def outgoingArcCount (G : Digraph V) (C : G.toSimpleGraphInclusive.Subgraph) : ℕ :=
  Nat.card {a : V × V // G.Adj a.1 a.2 ∧ a.1 ∈ C.verts ∧ a.2 ∉ C.verts}

/-- **Simple network.** A directed graph $N$ on a finite vertex set, with a vertex $r$, is simple
if it is a binary phylogenetic network with root $r$ (acyclic, every vertex reachable from $r$,
$r$ of in-degree $0$ and out-degree $2$, every other vertex a leaf, a tree vertex or a
reticulation, of in- and out-degrees $(1, 0)$, $(1, 2)$ or $(2, 1)$) with exactly one gall $C$
(a biconnected component of its underlying undirected graph $U(N)$ with more than one edge), and
every leaf of $N$ is adjacent in $U(N)$ to a vertex of $C$.

Source: introduced here for every binary phylogenetic network, for the simple networks of
[P. Gambette, K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1 phylogenetic
networks from triplets and clusters* (§2)][gambette2017level1], defined there for level-1
networks. -/
def IsSimpleNetwork [Finite V] (G : Digraph V) (r : V) : Prop :=
  IsNetwork G r ∧ ∃ C, (∀ C', IsGall G C' ↔ C' = C) ∧
    ∀ x, outDegree G x = 0 → ∃ v ∈ C.verts, G.toSimpleGraphInclusive.Adj x v

/-- **Subgraph subdividing a displayed phylogenetic tree.** Let $N$ be a directed graph on a finite
vertex set and $X$ its set of leaves, the vertices without outgoing arc. A directed graph $T$ on the
same vertices, with a set $W$ of vertices, is a subgraph of $N$ subdividing a phylogenetic tree on
$X$ if every arc of $T$ is an arc of $N$ between two vertices of $W$, $W$ contains $X$, and there
is a vertex $t \in W$ with no incoming arc and at least two outgoing arcs in $T$ such that every
vertex of $W$ is reachable from $t$ by a directed path in $T$, every vertex of $W$ other than $t$
has exactly one incoming arc in $T$, and every vertex of $W$ without outgoing arc in $T$ lies in
$X$.

Source: introduced here for every directed graph on a finite vertex set, for the phylogenetic trees
on $X$ displayed by $N$ of [P. Gambette, K. T. Huber and S. Kelk, *On the challenge of
reconstructing level-1 phylogenetic networks from triplets and clusters* (§3)][gambette2017level1],
which are defined there, for a phylogenetic network $N$ on $X$, as the phylogenetic trees $T'$ on
$X$ such that some subgraph of $N$ becomes $T'$ by repeatedly suppressing vertices of in-degree and
out-degree one. -/
def IsDisplayedSubdivision [Finite V] (G T : Digraph V) (W : Set V) : Prop :=
  (∀ a b, T.Adj a b → G.Adj a b ∧ a ∈ W ∧ b ∈ W) ∧ (∀ x, outDegree G x = 0 → x ∈ W) ∧
    ∃ t ∈ W, inDegree T t = 0 ∧ 2 ≤ outDegree T t ∧
      (∀ w ∈ W, Relation.ReflTransGen T.Adj t w) ∧ (∀ w ∈ W, w ≠ t → inDegree T w = 1) ∧
      ∀ w ∈ W, outDegree T w = 0 → outDegree G w = 0

/-- **Softwired cluster system** $\mathcal S(N)$. Let $N$ be a directed graph on a finite vertex
set and $X$ its set of leaves, the vertices without outgoing arc. $\mathcal S(N)$ is the set of the
subsets of $X$ of the form
$\{x \in X : x \text{ is reachable from } w \text{ by a directed path in } T\}$, paths of length
zero included, where $T$, with a set $W$ of vertices, is a subgraph of $N$ subdividing a
phylogenetic tree on $X$, and $w \in W$. Such a subgraph has all its arcs in $N$ between vertices
of $W$, $W \supseteq X$, a vertex $t \in W$ without incoming arc and with at least two outgoing
arcs in $T$ from which every vertex of $W$ is reachable in $T$, one incoming arc in $T$ at every
other vertex of $W$, and no vertex of $W$ outside $X$ without outgoing arc in $T$.

Source: introduced here for every directed graph on a finite vertex set, for the softwired cluster
system of [P. Gambette, K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1
phylogenetic networks from triplets and clusters* (§4.1)][gambette2017level1], defined there, for a
phylogenetic network $N$ on $X$, as the union, over the phylogenetic trees $T'$ on $X$ displayed by
$N$, of their clusters: for each vertex $u$ of $T'$, the leaves of $T'$ below $u$, or $\{u\}$ for a
leaf $u$. -/
def softwiredClusters [Finite V] (G : Digraph V) : Set (Set V) :=
  {C | ∃ (T : Digraph V) (W : Set V), IsDisplayedSubdivision G T W ∧
    ∃ w ∈ W, C = {x | outDegree G x = 0 ∧ Relation.ReflTransGen T.Adj w x}}

/-- **Triplet consistent with a directed graph.** Let $N$ be a directed graph and $a$, $b$, $c$
vertices of $N$. The triplet $ab|c$ is consistent with $N$ if $a$, $b$, $c$ are distinct vertices
of out-degree $0$, the out-degree being the number of outgoing arcs and $0$ when there are
infinitely many (on a finite vertex set: distinct leaves), and there are distinct vertices $v$ and
$w$ and directed paths in $N$ (sequences of distinct vertices, each joined to the next by an arc)
from $v$ to $c$, from $v$ to $w$, from $w$ to $a$ and from $w$ to $b$, such that no vertex is an
interior vertex (neither the first nor the last) of two of these paths.

Source: introduced here for every directed graph, for the triplets consistent with a network of
[P. Gambette, K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1 phylogenetic
networks from triplets and clusters* (§4.2)][gambette2017level1], defined there for binary level-1
networks with at least three leaves. -/
def IsConsistentTriplet (G : Digraph V) (a b c : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ outDegree G a = 0 ∧ outDegree G b = 0 ∧ outDegree G c = 0 ∧
    ∃ v w : V, v ≠ w ∧ ∃ P₁ P₂ P₃ P₄ : List V,
      P₁ ∈ G.paths ∧ P₁.head? = some v ∧ P₁.getLast? = some c ∧
      P₂ ∈ G.paths ∧ P₂.head? = some v ∧ P₂.getLast? = some w ∧
      P₃ ∈ G.paths ∧ P₃.head? = some w ∧ P₃.getLast? = some a ∧
      P₄ ∈ G.paths ∧ P₄.head? = some w ∧ P₄.getLast? = some b ∧
      [P₁, P₂, P₃, P₄].Pairwise fun P Q => P.tail.dropLast.Disjoint Q.tail.dropLast

/-- **Number of consistent triplets** $|\mathcal R(N)|$. The number of triplets $ab|c$ consistent
with a directed graph $N$ ($0$ if there were infinitely many), where a triplet is given by the pair
$\{a, b\}$ and the vertex $c$, so that $ab|c$ and $ba|c$ are one triplet. The triplet $ab|c$ is
consistent with $N$ when $a$, $b$, $c$ are distinct vertices of out-degree $0$, the out-degree
being the number of outgoing arcs and $0$ when there are infinitely many (on a finite vertex set:
distinct leaves), and there are distinct vertices $v$ and $w$ and directed paths from $v$ to $c$,
from $v$ to $w$, from $w$ to $a$ and from $w$ to $b$, no vertex being interior to two of them.

Source: introduced here for every directed graph, for the size of the triplet system $\mathcal R(N)$
of [P. Gambette, K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1 phylogenetic
networks from triplets and clusters* (§3.2 and §4.2)][gambette2017level1], defined there for binary
level-1 networks with at least three leaves, a triplet $ab|c$ being the binary phylogenetic tree on
$\{a, b, c\}$ in which $a$ and $b$ have a common ancestor other than the root. -/
noncomputable def tripletCount (G : Digraph V) : ℕ :=
  Set.ncard {t : Sym2 V × V | ∃ a b, t.1 = s(a, b) ∧ IsConsistentTriplet G a b t.2}

/-! ### Biconnected subgraphs -/

section Biconnected

variable {G : Digraph V}

private theorem deleteVerts_sup (H K : G.toSimpleGraphInclusive.Subgraph) (s : Set V) :
    (H ⊔ K).deleteVerts s = H.deleteVerts s ⊔ K.deleteVerts s := by
  ext x y
  · simp only [Subgraph.deleteVerts_verts, Subgraph.verts_sup, Set.mem_sdiff, Set.mem_union]
    tauto
  · simp only [Subgraph.deleteVerts_adj, Subgraph.sup_adj, Subgraph.verts_sup, Set.mem_union]
    constructor
    · rintro ⟨-, hx, -, hy, h | h⟩
      · exact Or.inl ⟨h.fst_mem, hx, h.snd_mem, hy, h⟩
      · exact Or.inr ⟨h.fst_mem, hx, h.snd_mem, hy, h⟩
    · rintro (⟨hxH, hx, hyH, hy, h⟩ | ⟨hxK, hx, hyK, hy, h⟩)
      · exact ⟨Or.inl hxH, hx, Or.inl hyH, hy, Or.inl h⟩
      · exact ⟨Or.inr hxK, hx, Or.inr hyK, hy, Or.inr h⟩

private theorem connected_deleteVerts_singleton {H : G.toSimpleGraphInclusive.Subgraph}
    (hH : IsBiconnected H) (v : V) : (H.deleteVerts {v}).Connected := by
  by_cases hv : v ∈ H.verts
  · exact hH.2 v hv
  · rw [← Subgraph.deleteVerts_inter_verts_left_eq, Set.inter_singleton_eq_empty.mpr hv,
      Subgraph.deleteVerts_empty]
    exact hH.1

/-- Two biconnected subgraphs sharing two distinct vertices have a biconnected union. -/
private theorem isBiconnected_sup {H K : G.toSimpleGraphInclusive.Subgraph} (hH : IsBiconnected H)
    (hK : IsBiconnected K) {a b : V} (hab : a ≠ b) (haH : a ∈ H.verts) (hbH : b ∈ H.verts)
    (haK : a ∈ K.verts) (hbK : b ∈ K.verts) : IsBiconnected (H ⊔ K) := by
  refine ⟨Subgraph.connected_sup hH.1.preconnected hK.1.preconnected ⟨a, haH, haK⟩, ?_⟩
  intro v _
  rw [deleteVerts_sup]
  obtain ⟨c, hcv, hcH, hcK⟩ : ∃ c, c ≠ v ∧ c ∈ H.verts ∧ c ∈ K.verts := by
    by_cases hav : a = v
    · exact ⟨b, fun hbv => hab (hav.trans hbv.symm), hbH, hbK⟩
    · exact ⟨a, hav, haH, haK⟩
  refine Subgraph.connected_sup (connected_deleteVerts_singleton hH v).preconnected
    (connected_deleteVerts_singleton hK v).preconnected ⟨c, ?_, ?_⟩
  · simp [hcH, hcv]
  · simp [hcK, hcv]

/-- Maximal biconnected subgraphs sharing two distinct vertices are equal. -/
private theorem eq_of_two_mem {B₁ B₂ : G.toSimpleGraphInclusive.Subgraph}
    (h₁ : Maximal IsBiconnected B₁) (h₂ : Maximal IsBiconnected B₂) {a b : V} (hab : a ≠ b)
    (ha₁ : a ∈ B₁.verts) (hb₁ : b ∈ B₁.verts) (ha₂ : a ∈ B₂.verts) (hb₂ : b ∈ B₂.verts) :
    B₁ = B₂ := by
  have hs := isBiconnected_sup h₁.prop h₂.prop hab ha₁ hb₁ ha₂ hb₂
  have e₁ : B₁ ⊔ B₂ ≤ B₁ := h₁.2 hs le_sup_left
  have e₂ : B₁ ⊔ B₂ ≤ B₂ := h₂.2 hs le_sup_right
  exact le_antisymm (le_sup_left.trans e₂) (le_sup_right.trans e₁)

/-- A maximal biconnected subgraph contains every edge between two of its vertices. -/
private theorem adj_of_maximal {B : G.toSimpleGraphInclusive.Subgraph}
    (hB : Maximal IsBiconnected B) {a b : V} (ha : a ∈ B.verts) (hb : b ∈ B.verts)
    (hab : G.toSimpleGraphInclusive.Adj a b) : B.Adj a b := by
  have hle : B ≤ B ⊔ G.toSimpleGraphInclusive.subgraphOfAdj hab := le_sup_left
  have hverts : B.verts = (B ⊔ G.toSimpleGraphInclusive.subgraphOfAdj hab).verts := by
    simp only [Subgraph.verts_sup, subgraphOfAdj_verts]
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact fun hx => Or.inl hx
    · rintro (hx | rfl | rfl)
      · exact hx
      · exact ha
      · exact hb
  have hbic : IsBiconnected (B ⊔ G.toSimpleGraphInclusive.subgraphOfAdj hab) := by
    refine ⟨hB.prop.1.mono hle hverts, fun v _ => ?_⟩
    refine (connected_deleteVerts_singleton hB.prop v).mono (Subgraph.deleteVerts_mono hle) ?_
    simp only [Subgraph.deleteVerts_verts, hverts]
  exact (hB.2 hbic hle).2 (by simp)

/-- In a biconnected subgraph with two further vertices, every vertex has two distinct
neighbours. -/
private theorem exists_two_adj_of_isBiconnected {B : G.toSimpleGraphInclusive.Subgraph}
    (hB : IsBiconnected B)
    {v : V} (hv : v ∈ B.verts) {x y : V} (hxy : x ≠ y) (hxv : x ≠ v) (hyv : y ≠ v)
    (hx : x ∈ B.verts) (hy : y ∈ B.verts) : ∃ a b, a ≠ b ∧ B.Adj v a ∧ B.Adj v b := by
  obtain ⟨w⟩ := hB.1.preconnected ⟨v, hv⟩ ⟨x, hx⟩
  have hne : (⟨v, hv⟩ : B.verts) ≠ ⟨x, hx⟩ := fun h => hxv (congrArg Subtype.val h).symm
  have ha : B.Adj v w.snd := w.adj_snd (w.not_nil_of_ne hne)
  set a : V := (w.snd : V)
  obtain ⟨c, hca, hcv, hc⟩ : ∃ c, c ≠ a ∧ c ≠ v ∧ c ∈ B.verts := by
    by_cases hxa : x = a
    · exact ⟨y, fun hya => hxy (hxa.trans hya.symm), hyv, hy⟩
    · exact ⟨x, hxa, hxv, hx⟩
  have hD := connected_deleteVerts_singleton hB a
  have hvD : v ∈ (B.deleteVerts {a}).verts := by simp [hv, ha.ne]
  have hcD : c ∈ (B.deleteVerts {a}).verts := by simp [hc, hca]
  obtain ⟨w'⟩ := hD.preconnected ⟨v, hvD⟩ ⟨c, hcD⟩
  have hne' : (⟨v, hvD⟩ : (B.deleteVerts {a}).verts) ≠ ⟨c, hcD⟩ :=
    fun h => hcv (congrArg Subtype.val h).symm
  have hb : (B.deleteVerts {a}).Adj v w'.snd := w'.adj_snd (w'.not_nil_of_ne hne')
  have hb' := Subgraph.deleteVerts_adj.mp hb
  exact ⟨a, w'.snd, fun h => hb'.2.2.2.1 (by simp [← h]), ha, hb'.2.2.2.2⟩

/-- A subgraph with more than one edge has three distinct vertices. -/
private theorem exists_three_of_one_lt {B : G.toSimpleGraphInclusive.Subgraph}
    (h : 1 < B.edgeSet.ncard) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ∈ B.verts ∧ y ∈ B.verts ∧ z ∈ B.verts := by
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ :=
    (Set.one_lt_ncard (Set.finite_of_ncard_pos (by omega))).mp h
  induction e₁ with
  | h a b =>
  induction e₂ with
  | h c d =>
  rw [Subgraph.mem_edgeSet] at he₁ he₂
  by_cases hc : c = a ∨ c = b
  · by_cases hd : d = a ∨ d = b
    · exfalso
      apply hne
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      · exact absurd rfl he₂.ne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl he₂.ne
    · push Not at hd
      exact ⟨a, b, d, he₁.ne, hd.1.symm, hd.2.symm, he₁.fst_mem, he₁.snd_mem, he₂.snd_mem⟩
  · push Not at hc
    exact ⟨a, b, c, he₁.ne, hc.1.symm, hc.2.symm, he₁.fst_mem, he₁.snd_mem, he₂.fst_mem⟩

private theorem le_deleteVerts_of_notMem {H K : G.toSimpleGraphInclusive.Subgraph} (hle : H ≤ K)
    {v : V} (hv : v ∉ H.verts) : H ≤ K.deleteVerts {v} := by
  refine ⟨fun x hx => ?_, fun x y hxy => ?_⟩
  · simp only [Subgraph.deleteVerts_verts, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨hle.1 hx, fun h => hv (h ▸ hx)⟩
  · rw [Subgraph.deleteVerts_adj]
    exact ⟨hle.1 hxy.fst_mem, fun h => hv (h ▸ hxy.fst_mem), hle.1 hxy.snd_mem,
      fun h => hv (h ▸ hxy.snd_mem), hle.2 hxy⟩

/-- A cycle, viewed as a subgraph, stays connected after deleting its starting vertex. -/
private theorem connected_deleteVerts_start {v : V} {c : G.toSimpleGraphInclusive.Walk v v}
    (hc : c.IsCycle) : (c.toSubgraph.deleteVerts {v}).Connected := by
  cases c with
  | nil => exact (hc.not_nil Walk.Nil.nil).elim
  | @cons _ y _ h p =>
    have hp : p.IsPath := ((Walk.cons_isCycle_iff p h).mp hc).1
    have key : ∀ r : G.toSimpleGraphInclusive.Walk v y, r.IsPath →
        r.toSubgraph = p.toSubgraph →
        ((Walk.cons h p).toSubgraph.deleteVerts {v}).Connected := by
      intro r hr hrp
      cases r with
      | nil => exact absurd rfl h.ne
      | @cons _ z _ h' q =>
        rw [Walk.cons_isPath_iff] at hr
        have hsub : (Walk.cons h p).toSubgraph = G.toSimpleGraphInclusive.subgraphOfAdj h ⊔
            (G.toSimpleGraphInclusive.subgraphOfAdj h' ⊔ q.toSubgraph) := by
          rw [Walk.toSubgraph, ← hrp, Walk.toSubgraph]
        have hqle : q.toSubgraph ≤ (Walk.cons h p).toSubgraph := by
          rw [hsub]
          exact le_sup_right.trans le_sup_right
        have hvq : v ∉ q.toSubgraph.verts := by
          rw [Walk.mem_verts_toSubgraph]
          exact hr.2
        refine q.toSubgraph_connected.mono (le_deleteVerts_of_notMem hqle hvq) ?_
        rw [Subgraph.deleteVerts_verts, hsub]
        ext x
        simp only [Subgraph.verts_sup, subgraphOfAdj_verts, Walk.verts_toSubgraph,
          Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_ofPred_eq]
        constructor
        · intro hx
          exact ⟨Or.inr (Or.inr hx), fun hxv => hr.2 (hxv ▸ hx)⟩
        · rintro ⟨hx | hx | hx, hxv⟩
          · rcases hx with rfl | rfl
            · exact absurd rfl hxv
            · exact q.end_mem_support
          · rcases hx with rfl | rfl
            · exact absurd rfl hxv
            · exact q.start_mem_support
          · exact hx
    exact key p.reverse hp.reverse (Walk.toSubgraph_reverse p)

/-- A cycle, viewed as a subgraph, is biconnected. -/
private theorem isBiconnected_toSubgraph {v : V} {c : G.toSimpleGraphInclusive.Walk v v}
    (hc : c.IsCycle) : IsBiconnected c.toSubgraph := by
  classical
  refine ⟨c.toSubgraph_connected, fun w hw => ?_⟩
  rw [Walk.mem_verts_toSubgraph] at hw
  rw [← Walk.toSubgraph_rotate c hw]
  exact connected_deleteVerts_start (hc.rotate hw)

/-- A cycle through `x`, built from two neighbours of `x` and a walk between them avoiding
`x`. -/
private theorem exists_isCycle_of_walk {x a b : V} (hab : a ≠ b)
    (ha : G.toSimpleGraphInclusive.Adj x a) (hb : G.toSimpleGraphInclusive.Adj x b)
    (W : G.toSimpleGraphInclusive.Walk a b) (hx : x ∉ W.support) :
    ∃ c : G.toSimpleGraphInclusive.Walk x x, c.IsCycle ∧
      ∀ y ∈ c.support, y = x ∨ y ∈ W.support := by
  classical
  have hP : W.bypass.IsPath := W.bypass_isPath
  have hPs : W.bypass.support ⊆ W.support := W.support_bypass_subset_support
  have hxP : x ∉ W.bypass.support := fun h => hx (hPs h)
  refine ⟨Walk.cons ha (W.bypass.concat hb.symm), ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨hP.concat hxP hb.symm, ?_⟩
    rw [Walk.edges_concat, List.concat_eq_append]
    intro hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hxP (W.bypass.fst_mem_support_of_mem_edges hmem)
    · rw [List.mem_singleton, Sym2.eq_iff] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
      · exact hab rfl
      · exact hab rfl
  · intro y hy
    rw [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.mem_singleton] at hy
    rcases hy with rfl | hy | rfl
    · exact Or.inl rfl
    · exact Or.inr (hPs hy)
    · exact Or.inl rfl

private theorem notMem_support_map_deleteVerts {B : G.toSimpleGraphInclusive.Subgraph} {a : V}
    {x y : (B.deleteVerts {a}).verts} (p : (B.deleteVerts {a}).coe.Walk x y) :
    a ∉ (p.map (B.deleteVerts {a}).hom).support := by
  rw [Walk.support_map, List.mem_map]
  rintro ⟨z, -, hz⟩
  have := z.2
  simp only [Subgraph.deleteVerts_verts, Set.mem_sdiff, Set.mem_singleton_iff] at this
  exact this.2 hz

private theorem mem_verts_of_mem_support_map {B : G.toSimpleGraphInclusive.Subgraph} {a : V}
    {x y : (B.deleteVerts {a}).verts} (p : (B.deleteVerts {a}).coe.Walk x y) {z : V}
    (hz : z ∈ (p.map (B.deleteVerts {a}).hom).support) : z ∈ B.verts := by
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨w, -, rfl⟩ := hz
  have := w.2
  simp only [Subgraph.deleteVerts_verts, Set.mem_sdiff, Set.mem_singleton_iff] at this
  exact this.1

/-- A cycle through any vertex of a biconnected subgraph that has two distinct neighbours. -/
private theorem exists_isCycle_of_isBiconnected {B : G.toSimpleGraphInclusive.Subgraph}
    (hB : IsBiconnected B) {x a b : V} (hab : a ≠ b) (ha : B.Adj x a) (hb : B.Adj x b) :
    ∃ c : G.toSimpleGraphInclusive.Walk x x, c.IsCycle ∧ ∀ y ∈ c.support, y ∈ B.verts := by
  have hD := connected_deleteVerts_singleton hB x
  have haD : a ∈ (B.deleteVerts {x}).verts := by simp [ha.snd_mem, ha.ne.symm]
  have hbD : b ∈ (B.deleteVerts {x}).verts := by simp [hb.snd_mem, hb.ne.symm]
  obtain ⟨w⟩ := hD.preconnected ⟨a, haD⟩ ⟨b, hbD⟩
  obtain ⟨c, hc, hcs⟩ := exists_isCycle_of_walk hab (B.adj_sub ha) (B.adj_sub hb)
    (w.map (B.deleteVerts {x}).hom) (notMem_support_map_deleteVerts w)
  refine ⟨c, hc, fun y hy => ?_⟩
  rcases hcs y hy with rfl | hy
  · exact ha.fst_mem
  · exact mem_verts_of_mem_support_map w hy

private theorem notMem_edges_cons {a b w : V} (h : G.toSimpleGraphInclusive.Adj a w)
    (q : G.toSimpleGraphInclusive.Walk w b) (hwb : w ≠ b) (hq : a ∉ q.support) :
    s(a, b) ∉ (Walk.cons h q).edges := by
  rw [Walk.edges_cons, List.mem_cons]
  rintro (he | he)
  · rw [Sym2.eq_iff] at he
    rcases he with ⟨-, he⟩ | ⟨he, -⟩
    · exact hwb he.symm
    · exact hq (by rw [he]; exact q.start_mem_support)
  · exact hq (q.fst_mem_support_of_mem_edges he)

/-- An edge of a biconnected subgraph whose ends have further neighbours is no bridge: its ends
stay joined after deleting it. -/
private theorem reachable_deleteEdges_of_isBiconnected {B : G.toSimpleGraphInclusive.Subgraph}
    (hB : IsBiconnected B) {a b w : V} (hab : B.Adj a b) (haw : B.Adj a w) (hwb : w ≠ b) :
    (G.toSimpleGraphInclusive.deleteEdges {s(a, b)}).Reachable a b := by
  have hD := connected_deleteVerts_singleton hB a
  have hwD : w ∈ (B.deleteVerts {a}).verts := by simp [haw.snd_mem, haw.ne.symm]
  have hbD : b ∈ (B.deleteVerts {a}).verts := by simp [hab.snd_mem, hab.ne.symm]
  obtain ⟨p⟩ := hD.preconnected ⟨w, hwD⟩ ⟨b, hbD⟩
  rw [reachable_deleteEdges_iff_exists_walk]
  exact ⟨Walk.cons (B.adj_sub haw) (p.map (B.deleteVerts {a}).hom),
    notMem_edges_cons _ _ hwb (notMem_support_map_deleteVerts p)⟩

/-- Every cycle lies in a maximal biconnected subgraph with more than one edge. -/
private theorem exists_maximal_of_isCycle [Finite V] {v : V}
    {c : G.toSimpleGraphInclusive.Walk v v} (hc : c.IsCycle) :
    ∃ B, Maximal IsBiconnected B ∧ c.toSubgraph ≤ B ∧ 1 < B.edgeSet.ncard := by
  classical
  obtain ⟨B, hle, hB⟩ := Finite.exists_le_maximal (isBiconnected_toSubgraph hc)
  refine ⟨B, hB, hle, ?_⟩
  have h3 : 3 ≤ c.edgeSet.ncard := by
    have : c.edgeSet = (c.edges.toFinset : Set (Sym2 V)) := by
      ext e
      simp [Walk.edgeSet]
    rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.edges_nodup,
      Walk.length_edges]
    exact hc.three_le_length
  have hsub : c.edgeSet ⊆ B.edgeSet := by
    rw [← Walk.edgeSet_toSubgraph]
    exact Subgraph.edgeSet_mono hle
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

end Biconnected

/-! ### Degrees and arcs of a binary network -/

section Network

variable {G : Digraph V} {r : V}

/-- Adjacency in the underlying graph: `SimpleGraph.fromRel_adj` for
`Digraph.toSimpleGraphInclusive`. -/
private theorem adj_iff {u v : V} :
    G.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ G.Adj v u) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem not_adj_of_adj [Finite V] (hN : IsNetwork G r) {u v : V} (h : G.Adj u v) :
    ¬ G.Adj v u :=
  fun h' => hN.1 u (Relation.TransGen.head h (Relation.TransGen.single h'))

private theorem ne_of_adj [Finite V] (hN : IsNetwork G r) {u v : V} (h : G.Adj u v) : u ≠ v := by
  rintro rfl
  exact hN.1 u (Relation.TransGen.single h)

private theorem inDegree_eq_card [Fintype V] [DecidableRel G.Adj] (v : V) :
    inDegree G v = (Finset.univ.filter fun u => G.Adj u v).card := by
  rw [inDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem outDegree_eq_card [Fintype V] [DecidableRel G.Adj] (v : V) :
    outDegree G v = (Finset.univ.filter fun w => G.Adj v w).card := by
  rw [Digraph.SecondNeighborhood.outDegree, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [Digraph.SecondNeighborhood.outNeighborhood]

open Classical in
private theorem card_arcs_eq_sum_out [Fintype V] :
    Nat.card {a : V × V // G.Adj a.1 a.2} = ∑ v, outDegree G v := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [outDegree_eq_card, Finset.card_filter]

open Classical in
private theorem card_arcs_eq_sum_in [Fintype V] :
    Nat.card {a : V × V // G.Adj a.1 a.2} = ∑ v, inDegree G v := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inDegree_eq_card, Finset.card_filter]

/-- The degree pattern of a binary network, vertex by vertex. -/
private theorem degrees [Finite V] (hN : IsNetwork G r) (v : V) :
    (v = r ∧ inDegree G v = 0 ∧ outDegree G v = 2) ∨
      (v ≠ r ∧ inDegree G v = 1 ∧ outDegree G v = 0) ∨
      (v ≠ r ∧ inDegree G v = 1 ∧ outDegree G v = 2) ∨
      (v ≠ r ∧ inDegree G v = 2 ∧ outDegree G v = 1) := by
  by_cases hv : v = r
  · subst hv
    exact Or.inl ⟨rfl, hN.2.2.1, hN.2.2.2.1⟩
  · rcases hN.2.2.2.2 v hv with ⟨h1, h0 | h2⟩ | h
    · exact Or.inr (Or.inl ⟨hv, h1, h0⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hv, h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hv, h⟩))

open Classical in
/-- The two counting identities of a binary network: with `A` its arcs, `n` its leaves and `h`
its reticulations, `|A| + 2n + h = 2|V|` and `|A| + 1 = |V| + h`. -/
private theorem card_arcs_identities [Finite V] (hN : IsNetwork G r) :
    Nat.card {a : V × V // G.Adj a.1 a.2} + 2 * leafCount G + reticulationCount G =
        2 * Nat.card V ∧
      Nat.card {a : V × V // G.Adj a.1 a.2} + 1 = Nat.card V + reticulationCount G := by
  have := Fintype.ofFinite V
  have hL : leafCount G = ∑ v, if outDegree G v = 0 then 1 else 0 := by
    rw [leafCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have hH : reticulationCount G = ∑ v, if inDegree G v = 2 then 1 else 0 := by
    rw [reticulationCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    exact Finset.sum_congr rfl fun v _ => by unfold IsReticulation; split_ifs <;> rfl
  have hV : Nat.card V = ∑ _v : V, 1 := by
    rw [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hr : (∑ v : V, if v = r then 1 else 0) = 1 := by
    rw [Finset.sum_ite_eq']
    simp
  constructor
  · rw [card_arcs_eq_sum_out, hL, hH, hV, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases degrees hN v with ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ <;>
      simp [hi, ho]
  · rw [card_arcs_eq_sum_in, hH, hV, ← hr, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases degrees hN v with ⟨rfl, hi, ho⟩ | ⟨hv, hi, ho⟩ | ⟨hv, hi, ho⟩ | ⟨hv, hi, ho⟩ <;>
      simp [*]

/-- In a binary network a vertex has at most three neighbours in the underlying graph. -/
private theorem card_neighbors_le [Finite V] (hN : IsNetwork G r) (v : V) (s : Finset V)
    (hs : ∀ w ∈ s, G.toSimpleGraphInclusive.Adj v w) : s.card ≤ 3 := by
  classical
  have := Fintype.ofFinite V
  have hsub : s ⊆ (Finset.univ.filter fun w => G.Adj v w) ∪
      (Finset.univ.filter fun u => G.Adj u v) := by
    intro w hw
    rcases (adj_iff.mp (hs w hw)).2 with h | h
    · exact Finset.mem_union_left _ (by simp [h])
    · exact Finset.mem_union_right _ (by simp [h])
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (Finset.univ.filter fun w => G.Adj v w)
    (Finset.univ.filter fun u => G.Adj u v)
  have hout : outDegree G v = (Finset.univ.filter fun w => G.Adj v w).card := outDegree_eq_card v
  have hin : inDegree G v = (Finset.univ.filter fun u => G.Adj u v).card := inDegree_eq_card v
  rw [← hout, ← hin] at h2
  rcases degrees hN v with ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ <;> omega

/-- A leaf has exactly one parent. -/
private theorem exists_unique_parent_of_leaf [Finite V] (hN : IsNetwork G r) {x : V}
    (hx : outDegree G x = 0) : ∃ p, G.Adj p x ∧ ∀ q, G.Adj q x → q = p := by
  classical
  have := Fintype.ofFinite V
  have hin : inDegree G x = 1 := by
    rcases degrees hN x with ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ <;> omega
  rw [inDegree_eq_card, Finset.card_eq_one] at hin
  obtain ⟨p, hp⟩ := hin
  have hpm : p ∈ Finset.univ.filter fun u => G.Adj u x := by
    rw [hp]
    exact Finset.mem_singleton_self p
  refine ⟨p, (Finset.mem_filter.mp hpm).2, fun q hq => ?_⟩
  have : q ∈ Finset.univ.filter fun u => G.Adj u x := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
  rw [hp] at this
  exact Finset.mem_singleton.mp this

/-- A leaf is no reticulation. -/
private theorem not_isReticulation_of_leaf [Finite V] (hN : IsNetwork G r) {x : V}
    (hx : outDegree G x = 0) : ¬ IsReticulation G x := by
  unfold IsReticulation
  rcases degrees hN x with ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ <;> omega

open Classical in
/-- A vertex of a binary network has in-degree at most one unless it is a reticulation. -/
private theorem inDegree_le [Finite V] (hN : IsNetwork G r) (v : V) :
    inDegree G v ≤ 1 + (if IsReticulation G v then 1 else 0) := by
  unfold IsReticulation
  rcases degrees hN v with ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ <;> simp [hi]

open Classical in
/-- A vertex that is not a leaf has out-degree two, or one if it is a reticulation. -/
private theorem outDegree_eq_of_ne_zero [Finite V] (hN : IsNetwork G r) {v : V}
    (hv : outDegree G v ≠ 0) : outDegree G v + (if IsReticulation G v then 1 else 0) = 2 := by
  unfold IsReticulation
  rcases degrees hN v with ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ | ⟨-, hi, ho⟩ <;> simp_all

/-- A walk from `a` to `b` in the underlying graph along a directed path, all of whose vertices
reach `b`. -/
private theorem exists_walk_of_reflTransGen [Finite V] (hN : IsNetwork G r) {a b : V}
    (hab : Relation.ReflTransGen G.Adj a b) :
    ∃ w : G.toSimpleGraphInclusive.Walk a b,
      ∀ y ∈ w.support, Relation.ReflTransGen G.Adj y b := by
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨Walk.nil, fun y hy => ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at hy
    rw [hy]
  | head hac hcb ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨Walk.cons (adj_iff.mpr ⟨ne_of_adj hN hac, Or.inl hac⟩) w, fun y hy => ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Relation.ReflTransGen.head hac hcb
    · exact hw y hy

end Network

/-! ### Galls of a binary level-1 network -/

section Galls

variable {G : Digraph V} {r : V}

private theorem not_adj_of_outDegree_eq_zero [Finite V] {v : V} (hv : outDegree G v = 0) (w : V) :
    ¬ G.Adj v w := by
  intro h
  have hfin : (Digraph.SecondNeighborhood.outNeighborhood G v).Finite := Set.toFinite _
  rw [Digraph.SecondNeighborhood.outDegree, Set.ncard_eq_zero hfin] at hv
  have : w ∈ Digraph.SecondNeighborhood.outNeighborhood G v := h
  rw [hv] at this
  exact this

/-- Every vertex of a gall has two distinct neighbours in it. -/
private theorem IsGall.exists_two_adj {C : G.toSimpleGraphInclusive.Subgraph} (hC : IsGall G C)
    {v : V} (hv : v ∈ C.verts) : ∃ a b, a ≠ b ∧ C.Adj v a ∧ C.Adj v b := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz⟩ := exists_three_of_one_lt hC.2
  rcases eq_or_ne v x with rfl | hvx
  · exact exists_two_adj_of_isBiconnected hC.1.prop hv hyz hxy.symm hxz.symm hy hz
  rcases eq_or_ne v y with rfl | hvy
  · exact exists_two_adj_of_isBiconnected hC.1.prop hv hxz hxy hyz.symm hx hz
  · exact exists_two_adj_of_isBiconnected hC.1.prop hv hxy hvx.symm hvy.symm hx hy

/-- A vertex of a gall has a neighbour in it other than a given one. -/
private theorem IsGall.exists_adj_ne {C : G.toSimpleGraphInclusive.Subgraph} (hC : IsGall G C)
    {v : V} (hv : v ∈ C.verts) (b : V) : ∃ a, a ≠ b ∧ C.Adj v a := by
  obtain ⟨a, a', haa', ha, ha'⟩ := hC.exists_two_adj hv
  by_cases hab : a = b
  · exact ⟨a', fun h => haa' (hab.trans h.symm), ha'⟩
  · exact ⟨a, hab, ha⟩

/-- No leaf lies in a gall. -/
private theorem IsGall.outDegree_ne_zero [Finite V] (hN : IsNetwork G r)
    {C : G.toSimpleGraphInclusive.Subgraph} (hC : IsGall G C) {v : V} (hv : v ∈ C.verts) :
    outDegree G v ≠ 0 := by
  intro h0
  obtain ⟨a, b, hab, ha, hb⟩ := hC.exists_two_adj hv
  obtain ⟨p, -, hp⟩ := exists_unique_parent_of_leaf hN h0
  have hav : G.Adj a v :=
    (adj_iff.mp (C.adj_sub ha)).2.resolve_left (not_adj_of_outDegree_eq_zero h0 a)
  have hbv : G.Adj b v :=
    (adj_iff.mp (C.adj_sub hb)).2.resolve_left (not_adj_of_outDegree_eq_zero h0 b)
  exact hab ((hp a hav).trans (hp b hbv).symm)

/-- Distinct galls share no vertex. -/
private theorem IsGall.eq_of_mem [Finite V] (hN : IsNetwork G r)
    {C₁ C₂ : G.toSimpleGraphInclusive.Subgraph} (h₁ : IsGall G C₁) (h₂ : IsGall G C₂) {v : V}
    (hv₁ : v ∈ C₁.verts) (hv₂ : v ∈ C₂.verts) : C₁ = C₂ := by
  classical
  by_contra hne
  obtain ⟨a₁, b₁, hab₁, ha₁, hb₁⟩ := h₁.exists_two_adj hv₁
  obtain ⟨a₂, b₂, hab₂, ha₂, hb₂⟩ := h₂.exists_two_adj hv₂
  have key : ∀ x, C₁.Adj v x → C₂.Adj v x → False := fun x hx₁ hx₂ =>
    hne (eq_of_two_mem h₁.1 h₂.1 hx₁.ne hx₁.fst_mem hx₁.snd_mem hx₂.fst_mem hx₂.snd_mem)
  have n1 : a₁ ≠ a₂ := fun h => key a₁ ha₁ (h ▸ ha₂)
  have n2 : a₁ ≠ b₂ := fun h => key a₁ ha₁ (h ▸ hb₂)
  have n3 : b₁ ≠ a₂ := fun h => key b₁ hb₁ (h ▸ ha₂)
  have n4 : b₁ ≠ b₂ := fun h => key b₁ hb₁ (h ▸ hb₂)
  have h4 : ({a₁, b₁, a₂, b₂} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab₁, n1, n2]),
      Finset.card_insert_of_notMem (by simp [n3, n4]), Finset.card_pair hab₂]
  have h3 := card_neighbors_le hN v {a₁, b₁, a₂, b₂} (by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact C₁.adj_sub ha₁
    · exact C₁.adj_sub hb₁
    · exact C₂.adj_sub ha₂
    · exact C₂.adj_sub hb₂)
  omega

open Classical in
/-- The counts behind a gall `C` with vertex set `S`: it contains exactly one reticulation, and
exactly `|S|` arcs join two of its vertices. -/
private theorem IsGall.counts [Fintype V] (hN : IsLevelOneNetwork G r)
    {C : G.toSimpleGraphInclusive.Subgraph} (hC : IsGall G C) :
    ((Finset.univ.filter fun v => v ∈ C.verts).filter fun v => IsReticulation G v).card = 1 ∧
      (Finset.univ.filter fun a : V × V => G.Adj a.1 a.2 ∧ a.1 ∈ C.verts ∧ a.2 ∈ C.verts).card =
        (Finset.univ.filter fun v => v ∈ C.verts).card := by
  set S := Finset.univ.filter fun v => v ∈ C.verts with hSdef
  set A := Finset.univ.filter fun a : V × V => G.Adj a.1 a.2 ∧ a.1 ∈ C.verts ∧ a.2 ∈ C.verts
  have hmemS : ∀ v, v ∈ S ↔ v ∈ C.verts := fun v => by simp [S]
  have hA : A = (S ×ˢ S).filter fun a => G.Adj a.1 a.2 := by
    ext a
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, hmemS]
    tauto
  have hAin : A.card = ∑ v ∈ S, (S.filter fun u => G.Adj u v).card := by
    rw [hA, Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => (Finset.card_filter _ _).symm
  have hAout : A.card = ∑ u ∈ S, (S.filter fun w => G.Adj u w).card := by
    rw [hA, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun v _ => (Finset.card_filter _ _).symm
  have hdeg : ∀ v ∈ S,
      2 ≤ (S.filter fun w => G.Adj v w).card + (S.filter fun u => G.Adj u v).card := by
    intro v hv
    obtain ⟨a, b, hab, ha, hb⟩ := hC.exists_two_adj ((hmemS v).mp hv)
    have hsub : ({a, b} : Finset V) ⊆
        (S.filter fun w => G.Adj v w) ∪ (S.filter fun u => G.Adj u v) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hx' : C.Adj v x := by rcases hx with rfl | rfl <;> assumption
      rcases (adj_iff.mp (C.adj_sub hx')).2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(hmemS x).mpr hx'.snd_mem, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(hmemS x).mpr hx'.snd_mem, h⟩)
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hab] at this
    exact this.trans (Finset.card_union_le _ _)
  have hge : S.card ≤ A.card := by
    have h := Finset.sum_le_sum hdeg
    rw [Finset.sum_add_distrib, ← hAout, ← hAin, Finset.sum_const, smul_eq_mul] at h
    omega
  obtain ⟨x, -, -, -, -, -, hx, -, -⟩ := exists_three_of_one_lt hC.2
  obtain ⟨t, htC, ht⟩ :=
    (Digraph.isAcyclic_iff_wellFounded.mp hN.1.1).has_min C.verts ⟨x, hx⟩
  have htS : t ∈ S := (hmemS t).mpr htC
  have hint : (S.filter fun u => G.Adj u t).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun u hu => ht u ((hmemS u).mp hu)
  have hle : ∀ v ∈ S.erase t,
      (S.filter fun u => G.Adj u v).card ≤ 1 + (if IsReticulation G v then 1 else 0) := by
    intro v _
    refine (Finset.card_le_card (t := Finset.univ.filter fun u => G.Adj u v)
      (fun u hu => ?_)).trans ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.2
    have hin : inDegree G v = (Finset.univ.filter fun u => G.Adj u v).card := inDegree_eq_card v
    rw [← hin]
    exact inDegree_le hN.1 v
  have hupper : A.card ≤ (S.card - 1) + (S.filter fun v => IsReticulation G v).card := by
    rw [hAin, ← Finset.add_sum_erase S _ htS, hint, zero_add]
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole,
      Nat.cast_id, Finset.card_erase_of_mem htS]
    gcongr
    exact Finset.erase_subset t S
  have hlev : (S.filter fun v => IsReticulation G v).card ≤ 1 := by
    have h := hN.2.1 C hC.1
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at h
    have he : S.filter (fun v => IsReticulation G v) =
        Finset.univ.filter (fun v => v ∈ C.verts ∧ IsReticulation G v) := by
      ext v
      simp [S]
    rw [he]
    convert h
  have hS1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨t, htS⟩
  constructor <;> omega

open Classical in
/-- A gall has at least four vertices. -/
private theorem IsGall.four_le_card [Fintype V] (hN : IsLevelOneNetwork G r)
    {C : G.toSimpleGraphInclusive.Subgraph} (hC : IsGall G C) :
    4 ≤ (Finset.univ.filter fun v => v ∈ C.verts).card := by
  obtain ⟨x, -, -, -, -, -, hx, -, -⟩ := exists_three_of_one_lt hC.2
  obtain ⟨a, b, hab, ha, hb⟩ := hC.exists_two_adj hx
  obtain ⟨c, hc, hcs⟩ := exists_isCycle_of_isBiconnected hC.1.prop hab ha hb
  have h4 := hN.2.2 x c hc
  have hsub : c.support.tail.toFinset ⊆ Finset.univ.filter fun v => v ∈ C.verts := by
    intro y hy
    rw [List.mem_toFinset] at hy
    simpa using hcs y (List.mem_of_mem_tail hy)
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support] at this
  omega

open Classical in
/-- A gall with vertex set `S` has `|S| - 1` outgoing arcs. -/
private theorem IsGall.outgoingArcCount_add_one [Fintype V] (hN : IsLevelOneNetwork G r)
    {C : G.toSimpleGraphInclusive.Subgraph} (hC : IsGall G C) :
    outgoingArcCount G C + 1 = (Finset.univ.filter fun v => v ∈ C.verts).card := by
  set S := Finset.univ.filter fun v => v ∈ C.verts
  have hmemS : ∀ v, v ∈ S ↔ v ∈ C.verts := fun v => by simp [S]
  obtain ⟨hR, hA⟩ := hC.counts hN
  have hout : outgoingArcCount G C =
      ∑ u ∈ S, (Finset.univ.filter fun w => G.Adj u w ∧ w ∉ C.verts).card := by
    rw [outgoingArcCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : (Finset.univ.filter fun a : V × V => G.Adj a.1 a.2 ∧ a.1 ∈ C.verts ∧ a.2 ∉ C.verts) =
        (S ×ˢ Finset.univ).filter fun a => G.Adj a.1 a.2 ∧ a.2 ∉ C.verts := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, hmemS,
        and_true]
      tauto
    rw [this, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
  have hin : (Finset.univ.filter fun a : V × V => G.Adj a.1 a.2 ∧ a.1 ∈ C.verts ∧ a.2 ∈ C.verts) =
      (S ×ˢ S).filter fun a => G.Adj a.1 a.2 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, hmemS]
    tauto
  have hinsum : (Finset.univ.filter fun a : V × V =>
      G.Adj a.1 a.2 ∧ a.1 ∈ C.verts ∧ a.2 ∈ C.verts).card =
        ∑ u ∈ S, (S.filter fun w => G.Adj u w).card := by
    rw [hin, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
  have hsplit : ∀ u ∈ S, outDegree G u = (S.filter fun w => G.Adj u w).card +
      (Finset.univ.filter fun w => G.Adj u w ∧ w ∉ C.verts).card := by
    intro u _
    rw [outDegree_eq_card, ← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hmemS]
      tauto
    · rw [Finset.disjoint_left]
      intro w hw hw'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmemS] at hw hw'
      exact hw'.2 hw.1
  have hsum : ∑ u ∈ S, outDegree G u =
      (Finset.univ.filter fun a : V × V => G.Adj a.1 a.2 ∧ a.1 ∈ C.verts ∧ a.2 ∈ C.verts).card +
        outgoingArcCount G C := by
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hinsum, hout]
  have hdeg : ∑ u ∈ S, (outDegree G u + if IsReticulation G u then 1 else 0) = ∑ _u ∈ S, 2 :=
    Finset.sum_congr rfl fun u hu =>
      outDegree_eq_of_ne_zero hN.1 (hC.outDegree_ne_zero hN.1 ((hmemS u).mp hu))
  rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, hR, Finset.sum_const,
    smul_eq_mul] at hdeg
  have hA' : (Finset.univ.filter fun a : V × V =>
      G.Adj a.1 a.2 ∧ a.1 ∈ C.verts ∧ a.2 ∈ C.verts).card = S.card := by
    convert hA
  omega

/-- The underlying graph of a network with one arc deleted. -/
private theorem toSimpleGraphInclusive_deleteArc {u v : V} (h : ¬ G.Adj v u) :
    ({ Adj := fun a b => G.Adj a b ∧ ¬ (a = u ∧ b = v) } : Digraph V).toSimpleGraphInclusive =
      G.toSimpleGraphInclusive.deleteEdges {s(u, v)} := by
  ext a b
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨hab, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · refine ⟨⟨hab, Or.inl h1⟩, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h2 ⟨rfl, rfl⟩
      · exact h h1
    · refine ⟨⟨hab, Or.inr h1⟩, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h h1
      · exact h2 ⟨rfl, rfl⟩
  · rintro ⟨⟨hab, h1 | h1⟩, h2⟩
    · exact ⟨hab, Or.inl ⟨h1, fun h3 => h2 (Or.inl h3)⟩⟩
    · exact ⟨hab, Or.inr ⟨h1, fun h3 => h2 (Or.inr ⟨h3.2, h3.1⟩)⟩⟩

/-- The underlying graph of a binary network is connected. -/
private theorem connected_of_isNetwork [Finite V] (hN : IsNetwork G r) :
    G.toSimpleGraphInclusive.Connected := by
  rw [connected_iff_exists_forall_reachable]
  exact ⟨r, fun v => (exists_walk_of_reflTransGen hN (hN.2.1 v)).elim fun w _ => ⟨w⟩⟩

/-- An arc between two vertices of a gall is no cut arc. -/
private theorem not_isCutArc_of_mem [Finite V] (hN : IsNetwork G r)
    {C : G.toSimpleGraphInclusive.Subgraph} (hC : IsGall G C) {u v : V} (huv : G.Adj u v)
    (hu : u ∈ C.verts) (hv : v ∈ C.verts) : ¬ IsCutArc G u v := by
  rintro ⟨-, hcut⟩
  have hCuv : C.Adj u v := adj_of_maximal hC.1 hu hv (adj_iff.mpr ⟨ne_of_adj hN huv, Or.inl huv⟩)
  obtain ⟨w, hwv, huw⟩ := hC.exists_adj_ne hu v
  have hreach := reachable_deleteEdges_of_isBiconnected hC.1.prop hCuv huw hwv
  rw [toSimpleGraphInclusive_deleteArc (not_adj_of_adj hN huv)] at hcut
  exact hcut ((connected_of_isNetwork hN).preconnected.connected_deleteEdges_of_not_isBridge
    (isBridge_iff.not.mpr (not_not.mpr hreach)))

/-- An arc that is no cut arc joins two vertices of a gall. -/
private theorem exists_gall_of_not_isCutArc [Finite V] (hN : IsNetwork G r) {u v : V}
    (huv : G.Adj u v) (hcut : ¬ IsCutArc G u v) :
    ∃ C, IsGall G C ∧ u ∈ C.verts ∧ v ∈ C.verts := by
  have hconn : (G.toSimpleGraphInclusive.deleteEdges {s(u, v)}).Connected := by
    rw [← toSimpleGraphInclusive_deleteArc (not_adj_of_adj hN huv)]
    by_contra h
    exact hcut ⟨huv, h⟩
  have hadj : G.toSimpleGraphInclusive.Adj u v := adj_iff.mpr ⟨ne_of_adj hN huv, Or.inl huv⟩
  obtain ⟨x, c, hc, he⟩ :=
    adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨hadj, hconn.preconnected u v⟩
  obtain ⟨B, hB, hle, h1⟩ := exists_maximal_of_isCycle hc
  refine ⟨B, ⟨hB, h1⟩, hle.1 ?_, hle.1 ?_⟩
  · rw [Walk.mem_verts_toSubgraph]
    exact c.fst_mem_support_of_mem_edges he
  · rw [Walk.mem_verts_toSubgraph]
    exact c.snd_mem_support_of_mem_edges he

/-- The arc into a leaf is a cut arc. -/
private theorem isCutArc_of_leaf [Finite V] (hN : IsNetwork G r) {p x : V} (hpx : G.Adj p x)
    (hx : outDegree G x = 0) : IsCutArc G p x := by
  refine ⟨hpx, fun hconn => ?_⟩
  rw [toSimpleGraphInclusive_deleteArc (not_adj_of_adj hN hpx)] at hconn
  obtain ⟨q, -, hq⟩ := exists_unique_parent_of_leaf hN hx
  obtain ⟨w⟩ := hconn.preconnected x p
  have hne : x ≠ p := (ne_of_adj hN hpx).symm
  have hadj := w.adj_snd (w.not_nil_of_ne hne)
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
  obtain ⟨hadj, hne'⟩ := hadj
  rcases (adj_iff.mp hadj).2 with h | h
  · exact not_adj_of_outDegree_eq_zero hx _ h
  · have h1 := hq _ h
    have h2 := hq _ hpx
    exact hne' (by rw [h1, ← h2, Sym2.eq_swap])

/-- Each reticulation lies in a gall. -/
private theorem exists_gall_of_isReticulation [Finite V] (hN : IsNetwork G r) {h : V}
    (hh : IsReticulation G h) : ∃ C, IsGall G C ∧ h ∈ C.verts := by
  classical
  have := Fintype.ofFinite V
  have hcard : 1 < (Finset.univ.filter fun u => G.Adj u h).card := by
    have hin : inDegree G h = (Finset.univ.filter fun u => G.Adj u h).card := inDegree_eq_card h
    rw [← hin]
    unfold IsReticulation at hh
    omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
  obtain ⟨w₁, hw₁⟩ := exists_walk_of_reflTransGen hN (hN.2.1 p₁)
  obtain ⟨w₂, hw₂⟩ := exists_walk_of_reflTransGen hN (hN.2.1 p₂)
  have hhW : h ∉ (w₁.reverse.append w₂).support := by
    intro hmem
    rw [Walk.support_append, Walk.support_reverse, List.mem_append, List.mem_reverse] at hmem
    rcases hmem with hmem | hmem
    · exact hN.1 h (Relation.TransGen.tail' (hw₁ h hmem) hp₁)
    · exact hN.1 h (Relation.TransGen.tail' (hw₂ h (List.mem_of_mem_tail hmem)) hp₂)
  obtain ⟨c, hc, -⟩ := exists_isCycle_of_walk hne
    (adj_iff.mpr ⟨(ne_of_adj hN hp₁).symm, Or.inr hp₁⟩)
    (adj_iff.mpr ⟨(ne_of_adj hN hp₂).symm, Or.inr hp₂⟩) _ hhW
  obtain ⟨B, hB, hle, h1⟩ := exists_maximal_of_isCycle hc
  exact ⟨B, ⟨hB, h1⟩, hle.1 c.start_mem_verts_toSubgraph⟩

end Galls

/-! ### Counting -/

/- Proof outline. The proofs count instead of following the source's inductions. Degrees give
|V| = 2n + 2h - 1 and |A| = 2n + 3h - 2 for a binary network with n leaves and h reticulations. In
a binary level-1 network every gall C has a vertex without parent in C, its vertices have at least
two neighbours in C and at most three in N, and it contains a cycle of U(N) through each of its
vertices; so C has as many arcs as vertices, at least four of them, exactly one reticulation, and
one outgoing arc fewer than vertices. Distinct galls share no vertex, each reticulation lies in a
gall, and an arc is a cut arc exactly when it lies in no gall. Hence g(N) = h,
|A| = n + c_N + Σ_C |V(C)|, and the non-reticulate vertices of the galls are among the n + h - 1
vertices that are neither leaves nor reticulations; both bounds follow. -/

section Counting

variable {G : Digraph V} {r : V}

/-- Every gall contains exactly one reticulation. -/
private theorem IsGall.existsUnique_reticulation [Finite V] (hN : IsLevelOneNetwork G r)
    {C : G.toSimpleGraphInclusive.Subgraph} (hC : IsGall G C) :
    ∃ v, v ∈ C.verts ∧ IsReticulation G v ∧
      ∀ w, w ∈ C.verts → IsReticulation G w → w = v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hC.counts hN).1
  have hvm : v ∈ (Finset.univ.filter fun v => v ∈ C.verts).filter fun v => IsReticulation G v :=
    by rw [hv]; exact Finset.mem_singleton_self v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvm
  refine ⟨v, hvm.1, hvm.2, fun w hw hwr => ?_⟩
  have hwm : w ∈ (Finset.univ.filter fun v => v ∈ C.verts).filter fun v => IsReticulation G v :=
    by simp [hw, hwr]
  rw [hv] at hwm
  exact Finset.mem_singleton.mp hwm

/-- In a binary level-1 network the galls are as many as the reticulations. -/
private theorem gallCount_eq_reticulationCount [Finite V] (hN : IsLevelOneNetwork G r) :
    gallCount G = reticulationCount G := by
  classical
  have := Fintype.ofFinite V
  have hex := fun C : {C // IsGall G C} => C.2.existsUnique_reticulation hN
  choose f hfC hfR hfU using hex
  refine Nat.card_eq_of_bijective (fun C => (⟨f C, hfR C⟩ : {v // IsReticulation G v}))
    ⟨fun C₁ C₂ h => ?_, fun v => ?_⟩
  · have h' : f C₁ = f C₂ := congrArg Subtype.val h
    exact Subtype.ext (C₁.2.eq_of_mem hN.1 C₂.2 (hfC C₁) (by rw [h']; exact hfC C₂))
  · obtain ⟨C, hC, hvC⟩ := exists_gall_of_isReticulation hN.1 v.2
    exact ⟨⟨C, hC⟩, Subtype.ext (hfU ⟨C, hC⟩ v.1 hvC v.2).symm⟩

open Classical in
/-- The arcs of a binary level-1 network: those into the `n` leaves, the `c_N` non-trivial cut
arcs, and, for each gall, as many arcs as it has vertices. -/
private theorem card_arcs_eq_add [Fintype V] (hN : IsLevelOneNetwork G r) :
    Nat.card {a : V × V // G.Adj a.1 a.2} = leafCount G + nontrivialCutArcCount G +
      ∑ C : {C // IsGall G C}, (Finset.univ.filter fun v => v ∈ C.1.verts).card := by
  set A := Finset.univ.filter fun a : V × V => G.Adj a.1 a.2
  have hAcard : Nat.card {a : V × V // G.Adj a.1 a.2} = A.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 := Finset.card_filter_add_card_filter_not (s := A) (fun a => IsCutArc G a.1 a.2)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := A.filter fun a => IsCutArc G a.1 a.2) (fun a => outDegree G a.2 = 0)
  have h3 : ((A.filter fun a => IsCutArc G a.1 a.2).filter fun a => outDegree G a.2 = 0).card =
      leafCount G := by
    rw [leafCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun a _ => a.2) (fun a ha => ?_) (fun a ha b hb hab => ?_)
      (fun x hx => ?_)
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.2
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      obtain ⟨p, -, hp⟩ := exists_unique_parent_of_leaf hN.1 ha.2
      have hab' : a.2 = b.2 := hab
      refine Prod.ext ?_ hab'
      rw [hp a.1 ha.1.1, hp b.1 (by rw [← hab'] at hb; exact hb.1.1)]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨p, hp, -⟩ := exists_unique_parent_of_leaf hN.1 hx
      exact ⟨(p, x), by simp [A, hp, isCutArc_of_leaf hN.1 hp hx, hx], rfl⟩
  have h4 : ((A.filter fun a => IsCutArc G a.1 a.2).filter fun a => ¬ outDegree G a.2 = 0).card =
      nontrivialCutArcCount G := by
    rw [nontrivialCutArcCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext a
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.1.1, h.1⟩, h.2⟩⟩
  have h5 : (A.filter fun a => ¬ IsCutArc G a.1 a.2).card =
      ∑ C : {C // IsGall G C}, (Finset.univ.filter fun v => v ∈ C.1.verts).card := by
    have hU : (A.filter fun a => ¬ IsCutArc G a.1 a.2) =
        Finset.univ.biUnion (fun C : {C // IsGall G C} => Finset.univ.filter
          fun a : V × V => G.Adj a.1 a.2 ∧ a.1 ∈ C.1.verts ∧ a.2 ∈ C.1.verts) := by
      ext a
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Subtype.exists, exists_prop]
      constructor
      · rintro ⟨hadj, hcut⟩
        obtain ⟨C, hC, hu, hv⟩ := exists_gall_of_not_isCutArc hN.1 hadj hcut
        exact ⟨C, hC, hadj, hu, hv⟩
      · rintro ⟨C, hC, hadj, hu, hv⟩
        exact ⟨hadj, not_isCutArc_of_mem hN.1 hC hadj hu hv⟩
    rw [hU, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun C _ => ?_
      convert (C.2.counts hN).2
    · intro C₁ _ C₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha₁ ha₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      exact hne (Subtype.ext (C₁.2.eq_of_mem hN.1 C₂.2 ha₁.2.1 ha₂.2.1))
  omega

open Classical in
/-- The vertices of a binary network are its leaves, its reticulations and the rest. -/
private theorem card_eq_leaves_add [Fintype V] (hN : IsNetwork G r) :
    Fintype.card V = leafCount G + reticulationCount G +
      (Finset.univ.filter fun v => outDegree G v ≠ 0 ∧ ¬ IsReticulation G v).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun v => outDegree G v = 0)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun v => ¬ outDegree G v = 0) (fun v => IsReticulation G v)
  have hL : (Finset.univ.filter fun v => outDegree G v = 0).card = leafCount G := by
    rw [leafCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hR : ((Finset.univ.filter fun v => ¬ outDegree G v = 0).filter
      fun v => IsReticulation G v).card = reticulationCount G := by
    rw [reticulationCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hv h0 => not_isReticulation_of_leaf hN h0 hv
  have hT : ((Finset.univ.filter fun v => ¬ outDegree G v = 0).filter
      fun v => ¬ IsReticulation G v) =
      Finset.univ.filter fun v => outDegree G v ≠ 0 ∧ ¬ IsReticulation G v := by
    rw [Finset.filter_filter]
  rw [Finset.card_univ] at h1
  rw [← hT]
  omega

open Classical in
/-- The vertices of a gall other than its reticulation are neither leaves nor reticulations, and
there are one fewer of them than vertices of the gall. -/
private theorem IsGall.card_filter_not_isReticulation [Fintype V] (hN : IsLevelOneNetwork G r)
    {C : G.toSimpleGraphInclusive.Subgraph} (hC : IsGall G C) :
    ((Finset.univ.filter fun v => v ∈ C.verts).filter fun v => ¬ IsReticulation G v) ⊆
        Finset.univ.filter (fun v => outDegree G v ≠ 0 ∧ ¬ IsReticulation G v) ∧
      ((Finset.univ.filter fun v => v ∈ C.verts).filter fun v => ¬ IsReticulation G v).card + 1 =
        (Finset.univ.filter fun v => v ∈ C.verts).card := by
  refine ⟨fun v hv => ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨hC.outDegree_ne_zero hN.1 hv.1, hv.2⟩
  · have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun v => v ∈ C.verts) (fun v => IsReticulation G v)
    have h1 := (hC.counts hN).1
    omega

open Classical in
/-- The non-reticulate vertices of the galls are distinct vertices that are neither leaves nor
reticulations. -/
private theorem sum_card_galls_le [Fintype V] (hN : IsLevelOneNetwork G r) :
    ∑ C : {C // IsGall G C},
        ((Finset.univ.filter fun v => v ∈ C.1.verts).filter fun v => ¬ IsReticulation G v).card ≤
      (Finset.univ.filter fun v => outDegree G v ≠ 0 ∧ ¬ IsReticulation G v).card := by
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card fun v hv => ?_
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
    obtain ⟨C, hv⟩ := hv
    exact (C.2.card_filter_not_isReticulation hN).1 hv
  · intro C₁ _ C₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hne (Subtype.ext (C₁.2.eq_of_mem hN.1 C₂.2 hv₁.1 hv₂.1))

end Counting

/-! ### The bounds -/

open Classical in
private theorem four_mul_gallCount_le_sum [Fintype V] {G : Digraph V} {r : V}
    (hN : IsLevelOneNetwork G r) :
    4 * gallCount G ≤
      ∑ C : {C // IsGall G C}, (Finset.univ.filter fun v => v ∈ C.1.verts).card := by
  have h := Finset.card_nsmul_le_sum (Finset.univ : Finset {C // IsGall G C})
    (fun C => (Finset.univ.filter fun v => v ∈ C.1.verts).card) 4
    (fun C _ => C.2.four_le_card hN)
  rw [smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  rw [gallCount]
  omega

/-- **Galls and non-trivial cut arcs of binary level-1 networks.** Let $N$ be a binary level-1
network with $n$ leaves: a binary phylogenetic network (acyclic, every vertex reachable from the
root, the root of in-degree $0$ and out-degree $2$, every other vertex of in- and out-degrees
$(1, 0)$, $(1, 2)$ or $(2, 1)$) in which every biconnected component of the underlying undirected
graph (a maximal subgraph that is connected and stays connected after deleting any one of its
vertices) contains at most one reticulation (vertex of in-degree two) and every cycle of the
underlying undirected graph has at least four vertices. Let $g(N)$ be its number of galls
(biconnected components of the underlying undirected graph with more than one edge) and $c_N$ its
number of non-trivial cut arcs (arcs whose deletion disconnects the underlying undirected graph and
whose head has an outgoing arc). Then, in the integers,

$$g(N) \le n - c_N - 2,$$

with equality if $N$ has no reticulation or every gall of $N$ has exactly three outgoing arcs (arcs
of $N$ whose tail lies in the gall and whose head does not).

Source: [P. Gambette, K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1
phylogenetic networks from triplets and clusters* (Theorem 3.2)][gambette2017level1], stated there
for $n \ge 2$, with a network without reticulation called a phylogenetic tree. -/
theorem gallCount_bound [Finite V] {G : Digraph V} {r : V} {n : ℕ}
    (hN : IsLevelOneNetwork G r) (hn : leafCount G = n) :
    (gallCount G : ℤ) ≤ n - nontrivialCutArcCount G - 2 ∧
      ((reticulationCount G = 0 ∨ ∀ C, IsGall G C → outgoingArcCount G C = 3) →
        (gallCount G : ℤ) = n - nontrivialCutArcCount G - 2) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hid₁, hid₂⟩ := card_arcs_identities hN.1
  have hA := card_arcs_eq_add hN
  have hg := gallCount_eq_reticulationCount hN
  have h4 := four_mul_gallCount_le_sum hN
  refine ⟨by omega, fun hcond => ?_⟩
  have hsum : ∑ C : {C // IsGall G C}, (Finset.univ.filter fun v => v ∈ C.1.verts).card =
      4 * gallCount G := by
    rcases hcond with h0 | h3
    · have hc : Fintype.card {C // IsGall G C} = 0 := by
        rw [← Nat.card_eq_fintype_card, ← gallCount, hg, h0]
      have hu : (Finset.univ : Finset {C // IsGall G C}) = ∅ :=
        Finset.univ_eq_empty_iff.mpr (Fintype.card_eq_zero_iff.mp hc)
      rw [hu, Finset.sum_empty, hg, h0, mul_zero]
    · rw [Finset.sum_congr rfl fun C _ => ?_, Finset.sum_const, smul_eq_mul, Finset.card_univ,
        gallCount, Nat.card_eq_fintype_card, mul_comm]
      have := C.2.outgoingArcCount_add_one hN
      rw [h3 C.1 C.2] at this
      omega
  omega

/-- **Vertices and arcs of proper binary level-1 networks.** Let $N$ be a proper binary level-1
network with $n$ leaves, vertex set $V$ and arc set $A$: a binary phylogenetic network (acyclic,
every vertex reachable from the root, the root of in-degree $0$ and out-degree $2$, every other
vertex of in- and out-degrees $(1, 0)$, $(1, 2)$ or $(2, 1)$) in which every biconnected component
of the underlying undirected graph (a maximal subgraph that is connected and stays connected after
deleting any one of its vertices) contains at most one reticulation (vertex of in-degree two),
some biconnected component contains one, and every cycle of the underlying undirected graph has at
least four vertices. Then $n \ge 3$,

$$2n + 1 \le |V| \le 3n - 2 \qquad \text{and} \qquad 2n + 1 \le |A| \le 3.5\,(n - 1),$$

and if $n = 3$ then $|V| = |A| = 7$ and $N$ is simple: it has exactly one gall $C$ (a biconnected
component of the underlying undirected graph with more than one edge), and every leaf is adjacent
to a vertex of $C$.

Source: [P. Gambette, K. T. Huber and S. Kelk, *On the challenge of reconstructing level-1
phylogenetic networks from triplets and clusters* (§2 and Lemma 3.1)][gambette2017level1]; the lemma
is stated there for $n \ge 3$, and §2 notes that proper level-1 networks have at least three
leaves. -/
theorem card_vertices_and_arcs_bounds [Finite V] {G : Digraph V} {r : V} {n : ℕ}
    (hN : IsProperLevelOneNetwork G r) (hn : leafCount G = n) :
    3 ≤ n ∧ 2 * n + 1 ≤ Nat.card V ∧ Nat.card V ≤ 3 * n - 2 ∧
      2 * n + 1 ≤ Nat.card {a : V × V // G.Adj a.1 a.2} ∧
      (Nat.card {a : V × V // G.Adj a.1 a.2} : ℝ) ≤ 3.5 * ((n : ℝ) - 1) ∧
      (n = 3 → Nat.card V = 7 ∧ Nat.card {a : V × V // G.Adj a.1 a.2} = 7 ∧
        IsSimpleNetwork G r) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hL1, hP⟩ := hN
  obtain ⟨hid₁, hid₂⟩ := card_arcs_identities hL1.1
  have hg := gallCount_eq_reticulationCount hL1
  have hV := card_eq_leaves_add hL1.1
  have hsum := sum_card_galls_le hL1
  -- at least one reticulation
  have hh : 1 ≤ reticulationCount G := by
    unfold IsLevel at hP
    push Not at hP
    obtain ⟨B, -, hB⟩ := hP
    obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (Nat.pos_iff_ne_zero.mp hB)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨⟨v, hv.2⟩⟩, inferInstance⟩)
  -- each gall has at least three non-reticulate vertices
  have h3 : 3 * gallCount G ≤ ∑ C : {C // IsGall G C},
      ((Finset.univ.filter fun v => v ∈ C.1.verts).filter fun v => ¬ IsReticulation G v).card := by
    have h := Finset.card_nsmul_le_sum (Finset.univ : Finset {C // IsGall G C})
      (fun C => ((Finset.univ.filter fun v => v ∈ C.1.verts).filter
        fun v => ¬ IsReticulation G v).card) 3
      (fun C _ => by
        have h1 := (C.2.card_filter_not_isReticulation hL1).2
        have h2 := C.2.four_le_card hL1
        omega)
    rw [smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at h
    rw [gallCount]
    omega
  rw [← Nat.card_eq_fintype_card] at hV
  have hle : 2 * reticulationCount G + 1 ≤ n := by omega
  refine ⟨by omega, by omega, by omega, by omega, ?_, fun h3n => ⟨by omega, by omega, ?_⟩⟩
  · have h7 : 2 * Nat.card {a : V × V // G.Adj a.1 a.2} + 7 ≤ 7 * n := by omega
    have h7' : (2 * Nat.card {a : V × V // G.Adj a.1 a.2} + 7 : ℝ) ≤ 7 * n := by
      exact_mod_cast h7
    rw [show (3.5 : ℝ) = 7 / 2 by norm_num]
    linarith
  · -- exactly one gall, and it carries every vertex that is neither a leaf nor a reticulation
    have hg1 : gallCount G = 1 := by omega
    obtain ⟨⟨C₀, hC₀⟩, hC₀u⟩ := Nat.card_eq_one_iff_exists.mp hg1
    have hT : (Finset.univ.filter fun v => outDegree G v ≠ 0 ∧ ¬ IsReticulation G v).card = 3 := by
      omega
    obtain ⟨hsub, hcard⟩ := hC₀.card_filter_not_isReticulation hL1
    have h4 := hC₀.four_le_card hL1
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : ∀ v, outDegree G v ≠ 0 → v ∈ C₀.verts := by
      intro v hv
      by_cases hvr : IsReticulation G v
      · obtain ⟨C, hC, hvC⟩ := exists_gall_of_isReticulation hL1.1 hvr
        have := congrArg Subtype.val (hC₀u ⟨C, hC⟩)
        simp only at this
        rwa [this] at hvC
      · have hvT : v ∈ Finset.univ.filter fun v => outDegree G v ≠ 0 ∧ ¬ IsReticulation G v := by
          simp [hv, hvr]
        rw [← heq] at hvT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvT
        exact hvT.1
    refine ⟨hL1.1, C₀, fun C' => ⟨fun hC' => ?_, fun h => h ▸ hC₀⟩, fun x hx => ?_⟩
    · exact congrArg Subtype.val (hC₀u ⟨C', hC'⟩)
    · obtain ⟨p, hp, -⟩ := exists_unique_parent_of_leaf hL1.1 hx
      have hp0 : outDegree G p ≠ 0 := fun h0 => not_adj_of_outDegree_eq_zero h0 x hp
      exact ⟨p, hmem p hp0, adj_iff.mpr ⟨(ne_of_adj hL1.1 hp).symm, Or.inr hp⟩⟩

end Domains.Biology.Phylogenetics.LevelOneNetworkSizeBounds
