# Polynomial-time recognition of clique-width at most 4 and FPT computation of clique-width

Is there a polynomial-time algorithm deciding whether a graph has clique-width at most $4$? More generally, is there an algorithm deciding clique-width at most $k$ in time $f(k)\,n^{O(1)}$? Graphs of clique-width at most $3$ are recognizable in polynomial time, while deciding clique-width at most $k$ with $k$ part of the input is NP-complete.

For $k \ge 1$, a *$k$-expression* is built from the operations: create a single vertex with a label in $\{1, \dots, k\}$; take the disjoint union of two labelled graphs; for labels $i \ne j$, add every edge between a vertex labelled $i$ and a vertex labelled $j$; and for labels $i, j$, relabel every vertex labelled $i$ to $j$. The *clique-width* $\operatorname{cw}(G)$ of a finite simple graph $G$ with at least one vertex is the least $k$ such that some $k$-expression produces a labelled graph whose underlying unlabelled graph is isomorphic to $G$; the graph with no vertices has clique-width $0$. Inputs are given by adjacency lists, and $n = |V(G)|$.

**Open questions.**

1. Is the set $\{G : \operatorname{cw}(G) \le 4\}$ decidable in time polynomial in $n$?
2. Is clique-width fixed-parameter tractable: is there a computable function $f$, a constant $c$ and an algorithm that decides $\operatorname{cw}(G) \le k$ in time $f(k)\,n^{c}$ for all inputs $(G, k)$?

Even an algorithm running in time $n^{g(k)}$ for each fixed $k \ge 4$ would answer the first question; for $k \le 3$ such algorithms are known.

## Depends on

- [Clique-width at most $k$](../../planar-graphs-and-minors/rank-width-and-vertex-minors/has-clique-width-at-most.md)

## Proof depends on

- [Rank-width is at most clique-width (Oum–Seymour)](../../planar-graphs-and-minors/rank-width-and-vertex-minors/has-rank-width-at-most-2.md)
- [Clique-width is bounded by an exponential in rank-width (Oum–Seymour)](../../planar-graphs-and-minors/rank-width-and-vertex-minors/has-clique-width-at-most-2.md)

## What would settle it

A polynomial-time algorithm for clique-width at most $4$ answers the first question positively, and a proof that this problem is NP-hard answers it negatively. An $f(k)\,n^{c}$ algorithm answers the second question positively; W[1]-hardness of clique-width parameterized by $k$, or NP-hardness for some fixed $k$, answers it negatively under standard assumptions. Polynomial-time approximation through rank-width, which bounds clique-width above and below, gives only an exponential-factor guarantee.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Graphs of clique-width at most $2$ are the cographs, recognizable in linear time, and Corneil, Habib, Lanlignel, Reed and Rotics gave a polynomial-time recognition algorithm for clique-width at most $3$. Fellows, Rosamond, Rotics and Szeider proved that [deciding clique-width at most $k$ is NP-complete](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/clique-width/clique-width-np-complete.md) when $k$ is part of the input. Oum and Seymour obtained, for each fixed $k$, a polynomial-time algorithm that outputs an expression with a number of labels exponential in $k$ or certifies $\operatorname{cw}(G) > k$.

## Sources

- D. G. Corneil, M. Habib, J.-M. Lanlignel, B. Reed and U. Rotics, "Polynomial-time recognition of clique-width $\le 3$ graphs", *Discrete Applied Mathematics* 160 (2012), https://doi.org/10.1016/j.dam.2011.03.020.
- M. R. Fellows, F. A. Rosamond, U. Rotics and S. Szeider, "Clique-width is NP-complete", *SIAM Journal on Discrete Mathematics* 23 (2009), 909–939, https://doi.org/10.1137/070687256.
- S. Oum and P. Seymour, "Approximating clique-width and branch-width", *Journal of Combinatorial Theory, Series B* 96 (2006), 514–528.
