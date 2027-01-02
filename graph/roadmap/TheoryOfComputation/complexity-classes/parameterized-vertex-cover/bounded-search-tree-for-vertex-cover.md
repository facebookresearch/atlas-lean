# Bounded search tree for vertex cover

Whether a graph with $n$ vertices and $m$ edges has a vertex cover of size at most $k$ can be decided in $O(2^k (n + m))$ time by the following branching algorithm, which also returns such a cover when one exists: if no edge remains, accept; if $k = 0$, reject; otherwise pick an edge $(u, v)$ and recurse on $(G - u, k - 1)$ and on $(G - v, k - 1)$. Correctness rests on the fact that every vertex cover contains $u$ or $v$; the recursion tree has depth at most $k$ and hence at most $2^k$ leaves.

## Proof depends on

- [Branching on an edge for vertex cover](branching-on-an-edge-for-vertex-cover.md)

## Expansion

The [branching step](branching-on-an-edge-for-vertex-cover.md) is stated, and the statement agrees with the cited source (Cygan et al., §1, pp. 5–6: at most $2^k$ recursive calls, each in linear time $O(n + m)$). This page becomes ready once these prerequisites are stated:

- Executable graph representations and size measures (proof prerequisite; not yet stated)
- Algorithm cost model (statement prerequisite; not yet stated)

## Sources

- R. G. Downey and M. R. Fellows, *Parameterized Complexity*, Springer, 1999
- M. Cygan et al., [*Parameterized Algorithms*](https://parameterized-algorithms.mimuw.edu.pl/parameterized-algorithms.pdf#page=37), Springer, 2015, authors' version dated May 30, 2016, §1, pp. 5–6 (the branching algorithm for the Bar Fight Prevention problem, that is, vertex cover, with $2^k$ recursive calls of linear time each)
