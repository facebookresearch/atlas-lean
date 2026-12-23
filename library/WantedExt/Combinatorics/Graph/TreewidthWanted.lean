/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Graph.GridMinor
public import MathlibExt.Combinatorics.Graph.TreewidthMinor
public import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality

/-!
# Tree-width: wanted theorems

A central theorem on tree-width whose proof is deferred: the well-quasi-ordering of graphs of
bounded tree-width (the bounded case of the graph minor theorem
`MetaMathlibExt.graph_minor_theorem`). Graph minors are `MetaMathlibExt.IsMinor` on bundled finite
graphs. Tree-width is `SimpleGraph.HasTreewidthAtMost`. The grid theorem of Robertson and Seymour,
`MetaMathlibExt.exists_grid_minor_of_not_hasTreewidthAtMost`, is proved in
`MathlibExt.Combinatorics.Graph.GridMinor`.

## References

* R. Diestel, *Graph Theory*, 6th edition, Chapter 12 (author's online preview of Chapter 12,
  PDF dated 28 June 2024, https://diestel-graph-theory.com/), Sections 12.4 and 12.6.
-/

@[expose] public section

namespace MetaMathlibExt

/-- **Graphs of bounded tree-width are well-quasi-ordered by minors (Robertson–Seymour).** For
every `k : ℕ`, every infinite sequence of finite graphs of tree-width at most `k` has two terms
`G i, G j` with `i < j` such that `G i` is a minor of `G j` (Diestel, *Graph Theory*, 6th ed.,
Theorem 12.4.2, stated there for tree-width `< k` with `k > 0`). -/
theorem_wanted exists_isMinor_of_hasTreewidthAtMost (k : ℕ) (G : ℕ → FinGraph.{0})
    (hG : ∀ n, (G n).G.HasTreewidthAtMost k) : ∃ i j, i < j ∧ IsMinor (G i) (G j)

end MetaMathlibExt
