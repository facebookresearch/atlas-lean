# Reachability by a walk shorter than the vertex count

Let $G$ be a simple undirected graph on a finite set $V$, given with an enumeration of its vertices, decidable vertex equality and decidable adjacency. For $u,v\in V$ and a natural number $n$, let $W_n(u,v)$ be the finite set of walks in $G$ from $u$ to $v$ with exactly $n$ edges. A walk may repeat vertices and edges. The empty walk at $u$ has length zero.

Then $v$ is reachable from $u$ if and only if $W_n(u,v)$ is nonempty for some $0\le n<|V|$.

## Sources

- The Mathlib Community, *mathlib4*, [`SimpleGraph.reachable_iff_exists_finsetWalkLength_nonempty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Connectivity/Finite.lean#L46-L54), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
