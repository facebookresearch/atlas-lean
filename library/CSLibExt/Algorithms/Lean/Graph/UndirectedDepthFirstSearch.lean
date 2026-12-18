/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DepthFirstSearch
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Depth-first search of a connected undirected graph

The recursive depth-first search of an undirected graph through an adjacency structure, as
Hopcroft and Tarjan give it (TR 73-165, §3, pp. 11–12): the call `DFS(v, u)`, in which `u` is the
father of `v`, numbers `v` with the next value of a counter and then scans the adjacency list of
`v`. An unnumbered neighbour `w` gives the tree arc `v → w` and the call `DFS(w, v)`; a numbered
neighbour `w` with a smaller number than `v` that is not the father gives the frond `v ⇢ w`; any
other neighbour is passed over.

* `IsAdjacencyStructure G adj`: the adjacency lists of `adj` list the neighbours of each vertex
  in the simple graph `G`, each exactly once.
* `SearchState`: the numbering (`0` for a vertex not yet numbered), the counter, the tree arcs
  as `(child, father)` pairs, the convention of `DepthFirstSearch.ParentRel` and
  `StronglyConnectedLowlink.TreeAncestor`, and the fronds as `(tail, head)` pairs, each list in
  the order built.
* `Call` and `Scan`: the procedure as a big-step relation between states, one rule for a call and
  four for the scan of an adjacency list; `none` stands for the father `0` of the start vertex.
* `IsSearchResult adj s τ`: the call `DFS(s, 0)` started with every vertex unnumbered, the counter
  at `0` and no arcs returns in `τ`.
* `SearchState.toDigraph`: the directed graph of the tree arcs and fronds of a state.

Hopcroft and Tarjan's triconnectivity report gives the same procedure for multigraphs, with an
extra test that lets a second edge to the father become a frond (TR 74-197, p. 11).

## References

* [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*, Cornell University TR 73-165,
  April 1973 (§3, pp. 9–12)][hopcroft1973planarity]
* [J. E. Hopcroft and R. E. Tarjan, *Dividing a Graph into Triconnected Components*, Cornell
  University TR 74-197, February 1974 (pp. 10–11)][hopcroft1974triconnected]
* [R. Tarjan, *Depth-First Search and Linear Graph Algorithms*, SIAM Journal on Computing 1(2)
  (1972), 146–160 (§2, pp. 147–148) (not read; unverified)][tarjan1972depth]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.UndirectedDepthFirstSearch

universe u

open DepthFirstSearch

/-- **Adjacency structure of a simple graph.** Let $V$ be a set, let $G$ be a simple graph on $V$,
that is, an undirected graph whose edges are unordered pairs of distinct vertices, no pair
occurring twice, and let $A$ be a directed adjacency graph on $V$: a list of the elements of $V$,
each occurring exactly once, together with a finite list $A(v)$ of elements of $V$ for each
$v \in V$. Then $A$ is an adjacency structure of $G$ when, for every $v \in V$, no element occurs
twice in $A(v)$, and, for all $v, w \in V$, $w$ occurs in $A(v)$ if and only if $v$ and $w$ are
adjacent in $G$.

Source: derived here, after [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*, Cornell
University TR 73-165, April 1973 (§3, pp. 9–10: adjacency lists and adjacency
structures)][hopcroft1973planarity], [J. E. Hopcroft and R. E. Tarjan, *Dividing a Graph into
Triconnected Components*, Cornell University TR 74-197, February 1974 (p. 10: adjacency lists and
adjacency structures)][hopcroft1974triconnected] and [R. Tarjan, *Depth-First Search and Linear
Graph Algorithms*, SIAM Journal on Computing 1(2) (1972), 146–160 (§2, Definition 1, p. 147:
adjacency lists and adjacency structures) (not read; unverified)][tarjan1972depth]. -/
structure IsAdjacencyStructure {V : Type u} (G : SimpleGraph V) (adj : DirectedAdjacency V) :
    Prop where
  nodup : ∀ v, (adj.adjacency v).Nodup
  edge_iff : ∀ v w, adj.Edge v w ↔ G.Adj v w

/-- **State of the depth-first search.** Let $V$ be a set. A state of the depth-first search on
$V$ consists of four components:
* a numbering $\mathrm{NUMBER}$, which assigns a natural number to each vertex, the value $0$
  standing for a vertex that has not been numbered;
* a counter $i$, a natural number;
* a finite list of ordered pairs of vertices, the tree arcs built so far in the order in which
  they were built, a tree arc $v \to w$ being recorded as the pair $(w, v)$;
* a finite list of ordered pairs of vertices, the fronds built so far in the order in which they
  were built, a frond $v \dashrightarrow w$ being recorded as the pair $(v, w)$.

A state imposes no condition relating its components.

Source: derived here, after [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*, Cornell
University TR 73-165, April 1973 (§3, pp. 11–12: the procedure DFS)][hopcroft1973planarity] and
[R. Tarjan, *Depth-First Search and Linear Graph Algorithms*, SIAM Journal on Computing 1(2)
(1972), 146–160 (§2, proof of Theorem 1, p. 148: the procedure DFS)
(not read; unverified)][tarjan1972depth]. -/
structure SearchState (V : Type u) where
  number : V → ℕ
  counter : ℕ
  parents : List (V × V)
  fronds : List (V × V)

mutual

/-- **A call of the procedure DFS.** Let $V$ be a set with decidable equality and let $A$ be a
directed adjacency graph on $V$, with adjacency list $A(x)$ for each $x \in V$. Let $v \in V$, let
$u$, the father of $v$ in the call, be either a vertex of $V$ or the value $0$, which stands for no
vertex, and let $\sigma$ and $\tau$ be states of the depth-first search on $V$, each made of a
numbering $\mathrm{NUMBER}$, a counter, a list of tree arcs and a list of fronds. The call
$\mathrm{DFS}(v, u)$ started in $\sigma$ returns in $\tau$ when the scan of the whole list $A(v)$
by the call $\mathrm{DFS}(v, u)$, started in the state obtained from $\sigma$ by setting both the
counter and $\mathrm{NUMBER}(v)$ to $i + 1$, where $i$ is the counter of $\sigma$, ends in $\tau$.
The calls and the scans are the least relations closed under this rule and the four rules of the
scan.

Source: derived here, after [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*, Cornell
University TR 73-165, April 1973 (§3, pp. 11–12: the procedure DFS)][hopcroft1973planarity] and
[R. Tarjan, *Depth-First Search and Linear Graph Algorithms*, SIAM Journal on Computing 1(2)
(1972), 146–160 (§2, proof of Theorem 1, p. 148: the procedure DFS)
(not read; unverified)][tarjan1972depth]. -/
inductive Call {V : Type u} [DecidableEq V] (adj : DirectedAdjacency V) :
    V → Option V → SearchState V → SearchState V → Prop
  | intro {v : V} {u : Option V} {σ τ : SearchState V}
      (scan : Scan adj v u (adj.adjacency v)
        { σ with
          number := Function.update σ.number v (σ.counter + 1)
          counter := σ.counter + 1 } τ) :
      Call adj v u σ τ

/-- **Scan of an adjacency list in a call of DFS.** Let $V$ be a set with decidable equality and
let $A$ be a directed adjacency graph on $V$. Let $v \in V$, let $u$ be either a vertex of $V$ or
the value $0$, which stands for no vertex and counts as different from every vertex, let $L$ be a
finite list of vertices, and let $\sigma$ and $\tau$ be states of the depth-first search on $V$,
each made of a numbering $\mathrm{NUMBER}$, a counter, a list of tree arcs and a list of fronds.
The scan of $L$ by the call $\mathrm{DFS}(v, u)$ started in $\sigma$ ends in $\tau$ when this
follows by finitely many applications of the following four rules and of the rule for calls, in
which $\mathrm{NUMBER}$ is read in the state $\sigma$ in which the scan of the list at hand starts.
* The scan of the empty list started in $\sigma$ ends in $\sigma$.
* If $L$ has first entry $w$ and remaining list $L'$, $\mathrm{NUMBER}(w) = 0$, the call
  $\mathrm{DFS}(w, v)$ started in the state obtained from $\sigma$ by adding the tree arc
  $v \to w$ at the end of its list of tree arcs returns in a state $\rho$, and the scan of $L'$ by
  the call $\mathrm{DFS}(v, u)$ started in $\rho$ ends in $\tau$, then the scan of $L$ started in
  $\sigma$ ends in $\tau$.
* If $L$ has first entry $w$ and remaining list $L'$, $\mathrm{NUMBER}(w) \ne 0$,
  $\mathrm{NUMBER}(w) < \mathrm{NUMBER}(v)$ and $w \ne u$, and the scan of $L'$ started in the
  state obtained from $\sigma$ by adding the frond $v \dashrightarrow w$ at the end of its list of
  fronds ends in $\tau$, then the scan of $L$ started in $\sigma$ ends in $\tau$.
* If $L$ has first entry $w$ and remaining list $L'$, $\mathrm{NUMBER}(w) \ne 0$, it is not the
  case that both $\mathrm{NUMBER}(w) < \mathrm{NUMBER}(v)$ and $w \ne u$, and the scan of $L'$
  started in $\sigma$ ends in $\tau$, then the scan of $L$ started in $\sigma$ ends in $\tau$.

Source: derived here, after [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*, Cornell
University TR 73-165, April 1973 (§3, pp. 11–12: the procedure DFS)][hopcroft1973planarity] and
[R. Tarjan, *Depth-First Search and Linear Graph Algorithms*, SIAM Journal on Computing 1(2)
(1972), 146–160 (§2, proof of Theorem 1, p. 148: the procedure DFS)
(not read; unverified)][tarjan1972depth]. -/
inductive Scan {V : Type u} [DecidableEq V] (adj : DirectedAdjacency V) :
    V → Option V → List V → SearchState V → SearchState V → Prop
  | nil {v : V} {u : Option V} {σ : SearchState V} : Scan adj v u [] σ σ
  | tree {v : V} {u : Option V} {w : V} {rest : List V} {σ ρ τ : SearchState V}
      (unnumbered : σ.number w = 0)
      (call : Call adj w (some v) { σ with parents := σ.parents ++ [(w, v)] } ρ)
      (scan : Scan adj v u rest ρ τ) :
      Scan adj v u (w :: rest) σ τ
  | frond {v : V} {u : Option V} {w : V} {rest : List V} {σ τ : SearchState V}
      (numbered : σ.number w ≠ 0) (lower : σ.number w < σ.number v) (notFather : some w ≠ u)
      (scan : Scan adj v u rest { σ with fronds := σ.fronds ++ [(v, w)] } τ) :
      Scan adj v u (w :: rest) σ τ
  | skip {v : V} {u : Option V} {w : V} {rest : List V} {σ τ : SearchState V}
      (numbered : σ.number w ≠ 0) (noFrond : ¬ (σ.number w < σ.number v ∧ some w ≠ u))
      (scan : Scan adj v u rest σ τ) :
      Scan adj v u (w :: rest) σ τ

end

/-- **Result of the depth-first search from a start vertex.** Let $V$ be a set with decidable
equality, let $A$ be a directed adjacency graph on $V$, let $s \in V$ and let $\tau$ be a state of
the depth-first search on $V$, made of a numbering $\mathrm{NUMBER}$, a counter, a list of tree
arcs and a list of fronds. Then $\tau$ is a result of the depth-first search of $A$ from $s$
when the call $\mathrm{DFS}(s, 0)$, with $0$ standing for no vertex, started in the initial state
returns in $\tau$; in the initial state $\mathrm{NUMBER}(x) = 0$ for every $x \in V$, the counter
is $0$, and there are no tree arcs and no fronds.

Source: derived here, after [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*, Cornell
University TR 73-165, April 1973 (§3, p. 12: the start of the search)][hopcroft1973planarity] and
[R. Tarjan, *Depth-First Search and Linear Graph Algorithms*, SIAM Journal on Computing 1(2)
(1972), 146–160 (§2, proof of Theorem 1, p. 148: the procedure DFS)
(not read; unverified)][tarjan1972depth]. -/
def IsSearchResult {V : Type u} [DecidableEq V] (adj : DirectedAdjacency V) (s : V)
    (τ : SearchState V) : Prop :=
  Call adj s none { number := fun _ => 0, counter := 0, parents := [], fronds := [] } τ

/-- **Directed graph of a state of the search.** Let $V$ be a set and let $\tau$ be a state of the
depth-first search on $V$. The directed graph of $\tau$ has vertex set $V$, and for all
$v, w \in V$ it has an arc from $v$ to $w$ exactly when $\tau$ records the tree arc $v \to w$,
that is, the pair $(w, v)$ occurs in its list of tree arcs, or the frond $v \dashrightarrow w$,
that is, the pair $(v, w)$ occurs in its list of fronds.

Source: derived here, after [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*, Cornell
University TR 73-165, April 1973 (§3, p. 10: the directed graph that a depth-first search makes
of an undirected graph)][hopcroft1973planarity] and [R. Tarjan, *Depth-First Search and Linear
Graph Algorithms*, SIAM Journal on Computing 1(2) (1972), 146–160 (§2, proof of Theorem 1,
p. 148: the directed graph of the tree arcs and fronds that the procedure DFS constructs)
(not read; unverified)][tarjan1972depth]. -/
def SearchState.toDigraph {V : Type u} (τ : SearchState V) : Digraph V where
  Adj v w := ParentRel τ.parents w v ∨ (v, w) ∈ τ.fronds

end Cslib.Algorithms.Lean.UndirectedDepthFirstSearch
