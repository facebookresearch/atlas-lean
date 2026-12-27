# Transitivity of nonadjacency

A simple graph is complete multipartite if nonadjacency is transitive: whenever $u$ is not adjacent to $v$ and $v$ is not adjacent to $w$, then $u$ is not adjacent to $w$. Since the graph is loopless and undirected, nonadjacency is already reflexive and symmetric. The condition also holds for the empty graph on no vertices.

Source: Mathlib, [`SimpleGraph.IsCompleteMultipartite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/CompleteMultipartite.lean#L64 "SimpleGraph.IsCompleteMultipartite").
