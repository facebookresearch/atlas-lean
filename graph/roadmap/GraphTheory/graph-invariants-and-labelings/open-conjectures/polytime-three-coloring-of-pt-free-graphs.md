# Polynomial-time 3-coloring of $P_t$-free graphs for $t \ge 8$

Fix $t \ge 8$. Is there a polynomial-time algorithm deciding whether a graph with no induced path on $t$ vertices is $3$-colorable? Polynomial algorithms are known for $t \le 7$, while $4$-coloring is NP-complete already on $P_7$-free graphs.

For $t \ge 1$ let $P_t$ be the path on $t$ vertices; a finite simple graph is *$P_t$-free* if it has no induced subgraph isomorphic to $P_t$. A graph $G$ is *$3$-colorable* if there is a map $c : V(G) \to \{1, 2, 3\}$ with $c(u) \ne c(v)$ for every edge $uv$.

**Open question.** For each fixed $t \ge 8$, is there an algorithm that decides $3$-colorability of $P_t$-free graphs on $n$ vertices in time polynomial in $n$? The list version, where each vertex has a list $L(v) \subseteq \{1, 2, 3\}$ of allowed colors, is asked as well.

$P_t$-free graphs are $P_{t'}$-free for $t' \ge t$, so a positive answer for $t$ gives one for all smaller values, and $t = 8$ is the least open case.

## Depends on

None.

## Proof depends on

None.

## What would settle it

A polynomial-time algorithm for every fixed $t$ settles it positively, and one for $P_8$-free graphs settles the least open case. NP-completeness of $3$-colorability on $P_t$-free graphs for some fixed $t$ settles it negatively.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Hoàng, Kamiński, Lozin, Sawada and Shu showed that $k$-colorability of $P_5$-free graphs is polynomial for every fixed $k$. Bonomo, Chudnovsky, Maceli, Schaudt, Stein and Zhong gave a polynomial-time algorithm for $3$-coloring, and list $3$-coloring, of $P_7$-free graphs. Huang showed that $4$-coloring is NP-complete on $P_7$-free graphs and $5$-coloring on $P_6$-free graphs. No NP-hardness result for $3$-coloring of $P_t$-free graphs is known for any $t$ in the cited versions.

## Sources

- F. Bonomo, M. Chudnovsky, P. Maceli, O. Schaudt, M. Stein and M. Zhong, "Three-coloring and list three-coloring of graphs without induced paths on seven vertices", *Combinatorica* 38 (2018).
- S. Huang, "Improved complexity results on $k$-coloring $P_t$-free graphs", *European Journal of Combinatorics* 51 (2016); arXiv:1304.5808.
- P. A. Golovach, M. Johnson, D. Paulusma and J. Song, "A survey on the computational complexity of coloring graphs with forbidden subgraphs", *Journal of Graph Theory* 84 (2017); arXiv:1407.1482v2.
- C. T. Hoàng, M. Kamiński, V. Lozin, J. Sawada and X. Shu, "Deciding $k$-colorability of $P_5$-free graphs in polynomial time", *Algorithmica* 57 (2010).
