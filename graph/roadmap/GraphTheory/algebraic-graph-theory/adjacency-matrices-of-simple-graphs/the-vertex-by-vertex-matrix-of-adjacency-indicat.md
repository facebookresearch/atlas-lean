# The vertex-by-vertex matrix of adjacency indicators

Let $G$ be a simple graph with vertex set $V$ and decidable adjacency, and let $R$ be a coefficient type with a designated zero and one. Its adjacency matrix is indexed by $V$ in both directions. The entry at $(u,v)$ is one if $u$ and $v$ are adjacent, and zero otherwise. No finiteness or ring operations are needed for the definition. A graph with no edges has the zero matrix, and if $V$ is empty there are no entries.

Source: Mathlib, [`SimpleGraph.adjMatrix`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/AdjMatrix.lean#L236 "SimpleGraph.adjMatrix").
