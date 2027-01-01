/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.BellmanFord.Basic
public import Mathlib.Data.EReal.Basic

/-!
# Negative-weight single-source shortest paths

The negative-weight single-source shortest paths problem for directed graphs with integer weights
bounded below by `-W`, on the weighted edge lists of Bellman–Ford:

* `distance E u v`: the distance from `u` to `v`, the infimum of the weights of the walks from `u`
  to `v`, in `ℤ ∪ {±∞}`;
* `IsShortestPathTree E s T`: `T` is a shortest-path tree rooted at `s` spanning the vertices
  reachable from `s`;
* `IsNegativeWeightSSSPAnswer`: the valid answers of the problem, a shortest-path tree or a
  directed cycle of negative weight.

## Conventions

A directed graph on the vertices `0, …, n - 1` is a list of weighted edges, one entry per edge, and
its walks are the weighted paths of Bellman–Ford. Distances are extended reals. A tree is the list
of its edges, and an answer is a tree (`Sum.inl`) or a cycle (`Sum.inr`).

## References

* For the definitions of this module, as credited on the repository page
  `graph/roadmap/ComputerScience/graph-algorithms/shortest-paths/near-linear-negative-weight-sssp/`
  `negative-weight-sssp-integer-weights.md`: [Aaron Bernstein, Danupon Nanongkai and Christian
  Wulff-Nilsen, *Negative-Weight Single-Source Shortest Paths in Near-linear
  Time*][bernstein2022negative] (abstract and Section 1 (Bellman-Ford and the scaling algorithms
  of Gabow, Gabow-Tarjan and Goldberg)) (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.NegativeWeightSSSP

open Cslib.Algorithms.Lean.BellmanFord

variable {n : ℕ}

/-- **Distance in a directed graph with integer weights.** Let $G = (V, E, w)$ be a directed graph
with integer weights $w : E \to \mathbb{Z}$. For $u, v \in V$, $\mathrm{dist}_G(u, v)$ is the
infimum of $w(P)$ over all directed $u$-$v$ walks $P$, with $\mathrm{dist}_G(u, v) = +\infty$ if
$v$ is not reachable from $u$ and $\mathrm{dist}_G(u, v) = -\infty$ if some $u$-$v$ walk meets a
cycle of negative total weight.

Here the graph is a list of weighted edges on the vertices $0, \dots, n - 1$, a walk is a weighted
path in it, an edge used several times counting each time, and the infimum is taken in the
extended reals; this Lean form is introduced here. Allowing any integer weights and any number of
edges is introduced here; the setting of the problem, with $m \ge n$ and weights at least $-W$ for
an integer $W \ge 2$, is the intended one.

Source: as defined on the repository page
`graph/roadmap/ComputerScience/graph-algorithms/shortest-paths/near-linear-negative-weight-sssp/`
`negative-weight-sssp-integer-weights.md`, which credits [Aaron Bernstein, Danupon Nanongkai and
Christian Wulff-Nilsen, *Negative-Weight Single-Source Shortest Paths in Near-linear
Time*][bernstein2022negative] (abstract and Section 1 (Bellman-Ford and the scaling algorithms of
Gabow, Gabow-Tarjan and Goldberg)) (not read; unverified). -/
noncomputable def distance (edges : List (Edge n)) (u v : Fin n) : EReal :=
  ⨅ (path : List (Edge n)) (_ : IsWeightedPath edges u v path), ((pathWeight path : ℝ) : EReal)

/-- **Shortest-path tree.** Let $G = (V, E, w)$ be a directed graph with integer weights and let
$s \in V$. A *shortest-path tree* rooted at $s$ that spans all vertices reachable from $s$ is a
tree $T$ of edges of $G$, rooted at $s$, containing every vertex reachable from $s$, such that the
tree path to each such vertex $v$ has weight $\mathrm{dist}_G(s, v)$.

Here $T$ is a list of edges of $G$ in which no edge enters $s$, no two edges enter the same vertex
and the source of every edge is reachable from $s$ along $T$; these make $T$ a tree rooted at $s$,
and the walks from $s$ along $T$ are its tree paths. This Lean form is introduced here. Allowing
any integer weights and any number of edges is introduced here; the setting of the problem, with
$m \ge n$ and weights at least $-W$ for an integer $W \ge 2$, is the intended one.

Source: as defined on the repository page
`graph/roadmap/ComputerScience/graph-algorithms/shortest-paths/near-linear-negative-weight-sssp/`
`negative-weight-sssp-integer-weights.md`, which credits [Aaron Bernstein, Danupon Nanongkai and
Christian Wulff-Nilsen, *Negative-Weight Single-Source Shortest Paths in Near-linear
Time*][bernstein2022negative] (abstract and Section 1 (Bellman-Ford and the scaling algorithms of
Gabow, Gabow-Tarjan and Goldberg)) (not read; unverified). -/
def IsShortestPathTree (edges : List (Edge n)) (source : Fin n) (tree : List (Edge n)) : Prop :=
  (∀ edge ∈ tree, edge ∈ edges) ∧
    (∀ edge ∈ tree, edge.target ≠ source) ∧
    (tree.map Edge.target).Nodup ∧
    (∀ edge ∈ tree, ∃ path, IsWeightedPath tree source edge.source path) ∧
    (∀ v, (∃ path, IsWeightedPath edges source v path) →
      ∃ path, IsWeightedPath tree source v path) ∧
    ∀ v path, IsWeightedPath tree source v path →
      ((pathWeight path : ℝ) : EReal) = distance edges source v

/-- **Negative-weight single-source shortest paths.** Let $G = (V, E, w)$ be a directed graph with
$n = |V|$ vertices, $m = |E| \ge n$ edges and integer weights $w : E \to \mathbb{Z}$, and let
$W \ge 2$ be an integer with $w(e) \ge -W$ for every $e \in E$. The *negative-weight single-source
shortest paths problem* (negative-weight SSSP) asks: given $G$ and a source $s \in V$, output
either

1. a shortest-path tree $T$ rooted at $s$ that spans all vertices reachable from $s$, so that the
   tree path to each such $v$ has weight $\mathrm{dist}_G(s, v)$, or
2. a directed cycle $C$ of $G$ with $w(C) < 0$.

Algorithms are analysed on the word RAM with words of $\Theta(\log(nM))$ bits, where $M \ge 2$
bounds $|w(e)|$ for every $e \in E$ (the lower bound $W$ does not bound positive weights), so that
every input weight and every sum of at most $n$ weights fits in $O(1)$ words.

Here the definition is the relation between an instance and its valid answers, and a directed
cycle is a nonempty closed walk whose edges leave pairwise distinct vertices; this Lean form is
introduced here. That $W \ge 2$, that
$m \ge n$ and that every weight is at least $-W$ are the page's assumptions; the definition does
not use them. The word RAM and its word size are the page's convention for running times; the
definition does not depend on them.

Source: as defined on the repository page
`graph/roadmap/ComputerScience/graph-algorithms/shortest-paths/near-linear-negative-weight-sssp/`
`negative-weight-sssp-integer-weights.md`, which credits [Aaron Bernstein, Danupon Nanongkai and
Christian Wulff-Nilsen, *Negative-Weight Single-Source Shortest Paths in Near-linear
Time*][bernstein2022negative] (abstract and Section 1 (Bellman-Ford and the scaling algorithms of
Gabow, Gabow-Tarjan and Goldberg)) (not read; unverified). -/
def IsNegativeWeightSSSPAnswer (W : ℤ) (_hW : 2 ≤ W) (edges : List (Edge n))
    (_hm : n ≤ edges.length) (_hw : ∀ edge ∈ edges, -W ≤ edge.weight) (source : Fin n) :
    List (Edge n) ⊕ List (Edge n) → Prop
  | .inl tree => IsShortestPathTree edges source tree
  | .inr cycle => cycle ≠ [] ∧ (∃ b, IsWeightedPath edges b b cycle) ∧
      (cycle.map Edge.source).Nodup ∧ pathWeight cycle < 0

end Cslib.Algorithms.Lean.NegativeWeightSSSP
