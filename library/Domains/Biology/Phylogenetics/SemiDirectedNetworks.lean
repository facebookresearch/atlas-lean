/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Set.Card

/-!
# Semi-directed phylogenetic networks

A **mixed graph** $G = (V, E, A)$ has undirected edges $E$ and directed arcs $A$, with no loops and
at most one edge or arc between two vertices (`MixedGraph`). Its degree $d(v)$ counts the edges and
arcs at a vertex $v$ (`MixedGraph.degree`), its in-degree $d^-(v)$ the arcs entering $v$ (`inDegree`
of the arcs), and its reticulations are its vertices of in-degree at least $2$.

* A **network with $k$ roots** (`IsNetwork`) is a finite directed acyclic graph with exactly $k$
  roots, the vertices of in-degree $0$, in which every other vertex has degree other than $2$ and
  every vertex $v$ has in-degree $0$, $1$ or $d(v) - 1$. With one root it is a rooted phylogenetic
  network; its leaves carry no labels here.
* Its **semi-deorientation** (`MixedGraph.IsSemiDeorientation`) replaces every arc $(u, v)$ whose
  head has in-degree $1$ by the edge $\{u, v\}$, keeping the arcs into reticulations, and then
  suppresses every root with two children of which at least one has in-degree $1$
  (`IsSuppressedRoot`): the root and its two links are replaced by one link between its children,
  an edge if both children have in-degree $1$ and otherwise an arc into the other child. The
  result can have two links between the same two vertices; it is a mixed graph $G$ exactly when
  the numbers of links it has between any two vertices (`semiDeorientationEdgeCount`,
  `semiDeorientationArcCount`) are those of $G$.
* A **semi-directed network** (`MixedGraph.IsSemiDirected`) is a mixed graph that is the
  semi-deorientation of a network with one root.
* A **semi-directed path** follows edges in either direction and arcs only forwards. A
  **$\wedge$-path** (`MixedGraph.IsWedgePath`) is a path that consists of two semi-directed paths
  leaving a common vertex. A **cycle** (`MixedGraph.IsCycle`) is a closed path through at least
  three distinct vertices, and a **sink** of a cycle (`MixedGraph.HasSink`) is a vertex of the
  cycle that the arcs from both of its neighbours on the cycle enter.
* The **reticulation number** (`MixedGraph.reticulationNumber`) is $|A| - |R|$, with $R$ the set
  of reticulations.

The characterization of semi-directed networks by these notions, and the formula for their
reticulation number, are stated in
`WantedExt.Biology.Phylogenetics.SemiDirectedNetworksWanted`.

## References

* [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
  semi-directed phylogenetic networks and their multi-rootable variants* (§2.1, §2.2 and
  §4)][holtgrefe2025characterizing] (not read; unverified).
-/

@[expose] public section

universe u

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts (inDegree)
open Digraph.SecondNeighborhood (outDegree)

namespace Domains.Biology.Phylogenetics.SemiDirectedNetworks

/-- **A mixed graph** $G = (V, E, A)$ on a vertex type $V$: a set $E$ of undirected edges
$\{u, v\}$ with $u \ne v$, and a set $A$ of arcs $(u, v)$ from a tail $u$ to a head $v$, such that
no arc is a loop, $(u, v)$ and $(v, u)$ are never both arcs, and no arc $(u, v)$ joins the two
ends of an edge $\{u, v\}$. So at most one edge or arc joins two vertices.

Source: [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
semi-directed phylogenetic networks and their multi-rootable variants* (§2.1, the definition of a
mixed graph, stated there for a nonempty vertex set)][holtgrefe2025characterizing]
(not read; unverified). -/
structure MixedGraph (V : Type*) where
  /-- The undirected edges: `edges.Adj u v` when `{u, v}` is an edge. -/
  edges : SimpleGraph V
  /-- The arcs: `arcs.Adj u v` when `(u, v)` is an arc, with tail `u` and head `v`. -/
  arcs : Digraph V
  /-- No arc is a loop and no two arcs join the same two vertices. -/
  isOriented : Digraph.SecondNeighborhood.IsOriented arcs
  /-- No arc joins the two ends of an edge. -/
  not_edges_adj_of_arcs_adj : ∀ ⦃u v⦄, arcs.Adj u v → ¬ edges.Adj u v

/-- A vertex $\rho$ of a finite directed graph $D$ is a **root suppressed by semi-deorientation**
when it has in-degree $0$ and out-degree $2$ and at least one of its two children has in-degree
$1$. A root whose two children both have in-degree at least $2$ is not suppressed.

Source: [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
semi-directed phylogenetic networks and their multi-rootable variants* (§2.2, the definitions of
suppressing a vertex and of the semi-deorientation)][holtgrefe2025characterizing]
(not read; unverified). -/
def IsSuppressedRoot {W : Type*} [Finite W] (D : Digraph W) (ρ : W) : Prop :=
  inDegree D ρ = 0 ∧ outDegree D ρ = 2 ∧ ∃ c, D.Adj ρ c ∧ inDegree D c = 1

/-- **A network with $k$ roots**: a finite directed acyclic graph $D$ with exactly $k$ roots, the
vertices of in-degree $0$, such that every vertex $v$ that is not a root has degree $d(v) \ne 2$
and every vertex $v$ has in-degree $d^-(v) \in \{0, 1, d(v) - 1\}$, where the degree $d(v)$ is the
in-degree plus the out-degree. With $k = 1$ this is a rooted phylogenetic network. Its leaves, the
vertices of in-degree $1$ and out-degree $0$, carry no labels, and their number is not bounded
below.

Source: [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
semi-directed phylogenetic networks and their multi-rootable variants* (§2.2, the definitions of
multi-rooted, $k$-rooted and rooted networks, stated there for networks whose leaves are labelled by
a set of at least two taxa)][holtgrefe2025characterizing] (not read; unverified). -/
def IsNetwork {W : Type*} [Finite W] (D : Digraph W) (k : ℕ) : Prop :=
  D.IsAcyclic ∧ (∀ v, inDegree D v ≠ 0 → inDegree D v + outDegree D v ≠ 2) ∧
    (∀ v, inDegree D v = 0 ∨ inDegree D v = 1 ∨
      inDegree D v = inDegree D v + outDegree D v - 1) ∧
    Nat.card {v // inDegree D v = 0} = k

open Classical in
/-- The **number of edges between $x$ and $y$** in the semi-deorientation of an acyclic finite
directed graph $D$, counted with multiplicity: $1$ if $D$ has an arc between $x$ and $y$ whose
head has in-degree $1$ (the semi-deorientation turns it into an edge), and $0$ otherwise, plus the
number of suppressed roots whose two children are $x$ and $y$, both of in-degree $1$. It is meant
for an acyclic $D$ (one with no loop and no two opposite arcs), such as a network, and for
distinct vertices $x$ and $y$ that are not suppressed roots.

Source: [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
semi-directed phylogenetic networks and their multi-rootable variants* (§2.2, the definitions of
suppressing a vertex and of the semi-deorientation)][holtgrefe2025characterizing]
(not read; unverified). -/
noncomputable def semiDeorientationEdgeCount {W : Type*} [Finite W] (D : Digraph W) (x y : W) :
    ℕ :=
  (if (D.Adj x y ∧ inDegree D y = 1) ∨ (D.Adj y x ∧ inDegree D x = 1) then 1 else 0) +
    Nat.card {ρ // IsSuppressedRoot D ρ ∧ D.Adj ρ x ∧ D.Adj ρ y ∧ inDegree D x = 1 ∧
      inDegree D y = 1}

open Classical in
/-- The **number of arcs from $x$ to $y$** in the semi-deorientation of an acyclic finite directed
graph $D$, counted with multiplicity: $1$ if $(x, y)$ is an arc of $D$ whose head $y$ has in-degree
other than $1$ (it keeps its direction), and $0$ otherwise, plus the number of suppressed roots
whose two children are $x$, of in-degree $1$, and $y$, of in-degree other than $1$. It is meant
for an acyclic $D$, such as a network, and for vertices $x$ and $y$ that are not suppressed
roots.

Source: [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
semi-directed phylogenetic networks and their multi-rootable variants* (§2.2, the definitions of
suppressing a vertex and of the semi-deorientation)][holtgrefe2025characterizing]
(not read; unverified). -/
noncomputable def semiDeorientationArcCount {W : Type*} [Finite W] (D : Digraph W) (x y : W) :
    ℕ :=
  (if D.Adj x y ∧ inDegree D y ≠ 1 then 1 else 0) +
    Nat.card {ρ // IsSuppressedRoot D ρ ∧ D.Adj ρ x ∧ D.Adj ρ y ∧ inDegree D x = 1 ∧
      inDegree D y ≠ 1}

namespace MixedGraph

variable {V : Type*} [Finite V] (G : MixedGraph V)

/-- The **degree** $d(v)$ of a vertex $v$ of a finite mixed graph: the number of edges and arcs
at $v$.

Source: [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
semi-directed phylogenetic networks and their multi-rootable variants* (§2.1, the definitions of the
degrees)][holtgrefe2025characterizing] (not read; unverified). -/
noncomputable def degree (v : V) : ℕ :=
  (G.edges.neighborSet v).ncard + inDegree G.arcs v + outDegree G.arcs v

/-- Two vertices $u$ and $v$ of a mixed graph are **adjacent** when an edge $\{u, v\}$ or an arc
$(u, v)$ or $(v, u)$ joins them.

Source: [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
semi-directed phylogenetic networks and their multi-rootable variants* (§2.1, the definitions of
paths and cycles)][holtgrefe2025characterizing] (not read; unverified). -/
def Adj (u v : V) : Prop :=
  G.edges.Adj u v ∨ G.arcs.Adj u v ∨ G.arcs.Adj v u

/-- A semi-directed path **can step from $u$ to $v$** in a mixed graph when $\{u, v\}$ is an edge
or $(u, v)$ is an arc.

Source: [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
semi-directed phylogenetic networks and their multi-rootable variants* (§2.1, the definition of a
semi-directed path)][holtgrefe2025characterizing] (not read; unverified). -/
def SemiAdj (u v : V) : Prop :=
  G.edges.Adj u v ∨ G.arcs.Adj u v

/-- A **$\wedge$-path between $u$ and $v$** in a mixed graph: a sequence $(p_0, \dots, p_m)$ of
distinct vertices with $p_0 = u$ and $p_m = v$, together with an index $i \le m$, such that
$(p_i, p_{i-1}, \dots, p_0)$ and $(p_i, p_{i+1}, \dots, p_m)$ are semi-directed paths: each step
follows an edge, in either direction, or an arc, in its own direction. Consecutive vertices of the
sequence are then adjacent, and the one-term sequence $(u)$ is a $\wedge$-path between $u$ and
itself.

Source: [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
semi-directed phylogenetic networks and their multi-rootable variants* (§2.1, the definition of a
$\wedge$-path)][holtgrefe2025characterizing] (not read; unverified). -/
def IsWedgePath (u v : V) (p : List V) : Prop :=
  p.Nodup ∧ p.head? = some u ∧ p.getLast? = some v ∧
    ∃ i < p.length, (p.take (i + 1)).reverse.IsChain G.SemiAdj ∧ (p.drop i).IsChain G.SemiAdj

/-- A **cycle** of a mixed graph, given by the sequence $(v_1, \dots, v_p)$ of its vertices:
$p \ge 3$ distinct vertices such that each $v_j$ with $j < p$ is adjacent to $v_{j+1}$, and $v_p$
is adjacent to $v_1$.

Source: [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
semi-directed phylogenetic networks and their multi-rootable variants* (§2.1, the definition of a
cycle)][holtgrefe2025characterizing] (not read; unverified). -/
def IsCycle (c : List V) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧ (c ++ c.take 1).IsChain G.Adj

/-- A sequence $(v_1, \dots, v_p)$ of vertices of a mixed graph, such as a cycle, **has a sink**:
a vertex $v_j$ whose two neighbours in the sequence, $v_{j-1}$ and $v_{j+1}$ (indices taken modulo
$p$, with $p \ge 3$), both have an arc into $v_j$. On a cycle such a vertex is a reticulation.

Source: [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
semi-directed phylogenetic networks and their multi-rootable variants* (§2.1, the definition of a
sink of a cycle)][holtgrefe2025characterizing] (not read; unverified). -/
def HasSink (c : List V) : Prop :=
  ∃ k a r b l, c.rotate k = a :: r :: b :: l ∧ G.arcs.Adj a r ∧ G.arcs.Adj b r

/-- The **reticulation number** $|A| - |R|$ of a finite mixed graph $(V, E, A)$, where $R$ is the
set of reticulations, the vertices of in-degree at least $2$ (subtraction of natural numbers,
truncated at $0$).

Source: [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
semi-directed phylogenetic networks and their multi-rootable variants* (§4, before Theorem
3)][holtgrefe2025characterizing] (not read; unverified). -/
noncomputable def reticulationNumber : ℕ :=
  {p : V × V | G.arcs.Adj p.1 p.2}.ncard - {v | 1 < inDegree G.arcs v}.ncard

open Classical in
/-- A mixed graph $G$ **is the semi-deorientation** of an acyclic finite directed graph $D$, up to
renaming the vertices: some injective map $f$ sends the vertices of $G$ onto the vertices of $D$
that are not suppressed roots, such that the semi-deorientation of $D$ has exactly one edge between
$f(x)$ and $f(y)$ when $\{x, y\}$ is an edge of $G$ and none otherwise, and exactly one arc from
$f(x)$ to $f(y)$ when $(x, y)$ is an arc of $G$ and none otherwise. The semi-deorientation replaces
each arc of $D$ whose head has in-degree $1$ by an edge and then suppresses the suppressed roots;
when this gives two links between the same two vertices, it is not a mixed graph, and $G$ is not
it. The definition is meant for an acyclic $D$ (one with no loop and no two opposite arcs), such
as a network (`IsNetwork`), for which the two counts are these numbers of edges and arcs.

Source: [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
semi-directed phylogenetic networks and their multi-rootable variants* (§2.2, the definitions of
suppressing a vertex and of the semi-deorientation)][holtgrefe2025characterizing]
(not read; unverified). -/
def IsSemiDeorientation {W : Type*} [Finite W] (D : Digraph W) : Prop :=
  ∃ f : V → W, Function.Injective f ∧ (∀ w, (∃ x, f x = w) ↔ ¬ IsSuppressedRoot D w) ∧
    (∀ x y, x ≠ y →
      semiDeorientationEdgeCount D (f x) (f y) = if G.edges.Adj x y then 1 else 0) ∧
    ∀ x y, semiDeorientationArcCount D (f x) (f y) = if G.arcs.Adj x y then 1 else 0

/-- A mixed graph is a **semi-directed network** when it is the semi-deorientation
(`IsSemiDeorientation`) of some network with one root (`IsNetwork`), that is, of a rooted
phylogenetic network, on some finite vertex type.

Source: [N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones and V. Moulton, *Characterizing
semi-directed phylogenetic networks and their multi-rootable variants* (§2.2, the definitions of
$k$-semi-directed and semi-directed networks)][holtgrefe2025characterizing]
(not read; unverified). -/
def IsSemiDirected {V : Type u} (G : MixedGraph V) : Prop :=
  ∃ (W : Type u) (_ : Finite W) (D : Digraph W), IsNetwork D 1 ∧ G.IsSemiDeorientation D

end MixedGraph

end Domains.Biology.Phylogenetics.SemiDirectedNetworks
