/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.StronglyConnectedLowlink
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Palm trees

A palm tree is a directed graph whose arcs are split into tree arcs and fronds: the tree arcs form
a rooted spanning tree, and each frond leads from a vertex to one of its ancestors in that tree.

`IsPalmTree P treeArcs frond` takes the directed graph as a Mathlib `Digraph`, the tree arcs as a
list of `(child, parent)` pairs, the form of the parent lists that
`StronglyConnectedLowlink.TreeAncestor` reads and that `DepthFirstSearch.dfs` records, and the
fronds as a relation. A `Digraph` may relate a vertex to itself; the field `loopless` rules that
out, as the sources' directed graphs have their edges between distinct vertices. The tree
conditions are those of a directed rooted tree: its undirected version is connected
(`SimpleGraph.fromRel` forgets directions and drops loops, and connectivity is
`SimpleGraph.Preconnected`, any two vertices joined by a walk), one vertex is entered by no tree
arc and every other vertex by exactly one. `Digraph.IsRootedTree` describes rooted trees by
acyclicity and reachability from the root instead, so it does not state these conditions as they
are written.

## References

* [J. E. Hopcroft and R. E. Tarjan, *Dividing a Graph into Triconnected Components*, Cornell
  University TR 74-197, February 1974 (pp. 3–5)][hopcroft1974triconnected]
* [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*, Cornell University TR 73-165,
  April 1973 (§3, p. 6)][hopcroft1973planarity]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.PalmTree

open DepthFirstSearch StronglyConnectedLowlink

/-- **Palm tree.** Let $V$ be a set and let $P$ be a directed graph with vertex set $V$, given by
its arcs: for all $v, w \in V$, either $P$ has an arc from $v$ to $w$ or it has none. Let $A$ be a
finite list of ordered pairs of elements of $V$, in which a pair may occur more than once, and let
$F$ be a binary relation on $V$. For $v, w \in V$, write $v \to w$, a tree arc, when the pair
$(w, v)$ occurs in $A$, and write $v \dashrightarrow w$, a frond, when $F$ relates $v$ to $w$.
Then $P$ is a palm tree with tree arcs given by $A$ and fronds given by $F$ exactly when the
following six conditions hold.

1. There is no $v \in V$ such that $P$ has an arc from $v$ to $v$.
2. For all $v, w \in V$, $P$ has an arc from $v$ to $w$ if and only if $v \to w$ or
   $v \dashrightarrow w$.
3. There are no $v, w \in V$ with both $v \to w$ and $v \dashrightarrow w$.
4. The tree arcs connect $V$ when their directions are ignored: for all $x, y \in V$ there are a
   natural number $k$ and vertices $y_0, y_1, \dots, y_k \in V$ with $y_0 = x$ and $y_k = y$ such
   that, for each $i$ with $1 \le i \le k$, the vertices $y_{i-1}$ and $y_i$ are distinct and
   $y_{i-1} \to y_i$ or $y_i \to y_{i-1}$.
5. There is a vertex $r \in V$, a root, such that there is no $u \in V$ with $u \to r$, and for
   every $v \in V$ with $v \ne r$ there is exactly one $u \in V$ with $u \to v$.
6. For all $v, w \in V$ with $v \dashrightarrow w$, there are a natural number $k$ and vertices
   $x_0, x_1, \dots, x_k \in V$ with $x_0 = w$ and $x_k = v$ such that $x_{i-1} \to x_i$ for each
   $i$ with $1 \le i \le k$.

Source: derived here, after [J. E. Hopcroft and R. E. Tarjan, *Dividing a Graph into Triconnected
Components*, Cornell University TR 74-197, February 1974 (p. 3: directed graphs, whose edges join
distinct vertices; p. 4: trees, spanning trees and ancestors; p. 5: palm
trees)][hopcroft1974triconnected] and [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*,
Cornell University TR 73-165, April 1973 (§3, p. 6: directed graphs and the undirected version of
a directed graph)][hopcroft1973planarity]. -/
structure IsPalmTree {V : Type*} (P : Digraph V) (treeArcs : List (V × V))
    (frond : V → V → Prop) : Prop where
  loopless : ∀ v, ¬ P.Adj v v
  adj_iff : ∀ v w, P.Adj v w ↔ ParentRel treeArcs w v ∨ frond v w
  not_frond_of_parentRel : ∀ v w, ParentRel treeArcs w v → ¬ frond v w
  preconnected : (SimpleGraph.fromRel fun v w => ParentRel treeArcs w v).Preconnected
  exists_root : ∃ r, (∀ u, ¬ ParentRel treeArcs r u) ∧ ∀ v, v ≠ r → ∃! u, ParentRel treeArcs v u
  treeAncestor_of_frond : ∀ v w, frond v w → TreeAncestor treeArcs w v

end Cslib.Algorithms.Lean.PalmTree
