/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Kernel-perfect orientations of edge-indexed multigraphs

The orientation chooses the tail among the endpoints of each individual edge; its head is the
other endpoint. In particular two edges with the same unordered endpoints can point in opposite
directions. Independence does not depend on these choices, so it is tested in the underlying
simple graph, while absorption is witnessed by an oriented edge of the multigraph.
-/

namespace SimpleGraph.EdgeIndexedMultigraph

/-- **Kernel-perfect orientations.** Orient each edge of a finite loopless multigraph $M$,
including a separate choice for each parallel edge. The orientation is kernel-perfect if
every vertex set $S$ contains an independent set $K$ such that each vertex of $S\setminus K$
sends an edge to a vertex of $K$. Such a $K$ is a kernel of the subgraph induced by $S$.

Sources:
- O. V. Borodin, A. V. Kostochka and D. R. Woodall, *On kernel-perfect orientations of line
  graphs*, Discrete Math. 191 (1998), [§1, pp. 45–46](https://kostochk.web.illinois.edu/docs/2000/dm1998BorWoo.pdf#page=1),
  give the independence and absorption conditions for kernels, require kernels on induced
  subgraphs, and treat the two common ends of parallel edges separately in a line
  multigraph. Choosing a tail for each edge identity is the convention used here.
- J. McDonald, *On Galvin orientations of line graphs and list-edge-colouring*,
  §1, p. 2 and §2, p. 3. -/
@[expose] public def IsKernelPerfectOrientation {V E : Type*} (M : EdgeIndexedMultigraph V E)
    (tail : (e : E) → {v : V // M.Inc v e}) : Prop :=
  ∀ S : Set V, ∃ K ⊆ S, M.underlying.IsIndepSet K ∧
    ∀ v ∈ S \ K, ∃ e : E, (tail e).val = v ∧ Sym2.Mem.other (tail e).property ∈ K

end SimpleGraph.EdgeIndexedMultigraph
