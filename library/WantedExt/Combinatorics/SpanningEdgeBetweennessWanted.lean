/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree

/-! # Spanning trees through an edge, by a two-row minor of the Laplacian -/

public section

open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted

namespace WantedExt.Combinatorics.SpanningEdgeBetweennessWanted

/-- **Spanning trees through an edge.** Let $G = (V, E)$ be a connected simple graph on a finite
vertex set and let $L$ be its Laplacian matrix over $\mathbb{Z}$, the difference of the diagonal
matrix of degrees and the adjacency matrix. For distinct vertices $i, j$, write $L_{(ij)}$ for
the submatrix of $L$ with the rows and the columns of $i$ and of $j$ deleted. If $e = (i, j)$ is
an edge of $G$, then $\det L_{(ij)}$ equals the number of spanning trees of $G$ that contain $e$.

The connectedness of $G$ is the page's; the statement does not use it, because the minor and the
count of spanning trees through the edge are defined for every finite simple graph, and both are
zero when $G$ is disconnected.

Source: as stated on the repository page
`spanning-edge-betweenness-via-the-matrix-tree-theorem.md` in
`spanning-edge-betweenness-of-minimum-spanning-trees` under
`graph/roadmap/Biology/phylogenetics/distance-methods`, which credits [A. S. Teixeira,
P. T. Monteiro, J. A. Carriço, M. Ramirez and A. P. Francisco, *Not seeing the forest for the
trees: size of the minimum spanning trees (MSTs) forest and branch significance in MST-based
phylogenetic analysis* (Theorems 1-2)][teixeira2015forest] (not read; unverified). -/
public theorem_wanted det_submatrix_ne_ne_eq_card_spanningTree_adj {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (_hG : G.Connected) {i j : V}
    (hadj : G.Adj i j) :
    ((G.lapMatrix ℤ).submatrix (Subtype.val : {v : V // v ≠ i ∧ v ≠ j} → V)
        (Subtype.val : {v : V // v ≠ i ∧ v ≠ j} → V)).det
      = (Nat.card {T : G.Subgraph // IsSpanningTree T ∧ T.Adj i j} : ℤ)

end WantedExt.Combinatorics.SpanningEdgeBetweennessWanted
