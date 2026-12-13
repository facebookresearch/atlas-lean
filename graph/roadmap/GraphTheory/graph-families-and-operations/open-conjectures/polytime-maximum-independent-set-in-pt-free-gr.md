# Polynomial-time maximum weight independent set in $P_t$-free graphs for $t \ge 7$

Fix $t \ge 7$. Is there a polynomial-time algorithm that computes a maximum-weight independent set in every vertex-weighted graph with no induced path on $t$ vertices? Polynomial algorithms are known for $t \le 6$, and quasi-polynomial ones for every $t$.

For $t \ge 1$ let $P_t$ be the path on $t$ vertices. A finite simple graph $G$ is *$P_t$-free* if no induced subgraph of $G$ is isomorphic to $P_t$. Given $G$ with $n$ vertices and weights $w : V(G) \to \mathbb{Q}_{\ge 0}$, the *maximum weight independent set* problem asks for an independent set $S \subseteq V(G)$ maximizing $w(S) = \sum_{v \in S} w(v)$.

**Open question.** For each fixed $t \ge 7$, is there an algorithm that solves maximum weight independent set on $P_t$-free graphs in time polynomial in $n$ and the bit size of $w$? The unweighted version, with $w \equiv 1$, is open as well.

Since $P_t$-free graphs are $P_{t'}$-free for $t' \ge t$, a positive answer for some $t$ implies it for all smaller $t$, and the case $t = 7$ is the least open one.

## Depends on

None.

## Proof depends on

None.

## What would settle it

A polynomial-time algorithm for every fixed $t$ settles it positively, and one for $t = 7$ settles the least open case. NP-hardness for some fixed $t$ settles it negatively; by the known quasi-polynomial algorithms this would place NP in quasi-polynomial time and so contradict the Satisfiability Hypothesis (Weak ETH; MIT Hardness Group, arXiv:2611.02650v2, unrefereed), the surviving subexponential assumption after the late-2026 refutations of ETH (Mazor and Pass, ECCC TR26-347, unrefereed), which is why a polynomial-time answer is widely expected.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Lokshtanov, Vatshelle and Villanger solved the problem in polynomial time on $P_5$-free graphs, and Grzesik, Klimošová, Pilipczuk and Pilipczuk on $P_6$-free graphs. Gartland and Lokshtanov gave a quasi-polynomial-time algorithm for every fixed $t$, later simplified by Pilipczuk, Pilipczuk and Rzążewski.

## Sources

- D. Lokshtanov, M. Vatshelle and Y. Villanger, "Independent set in $P_5$-free graphs in polynomial time", SODA (2014), https://doi.org/10.1137/1.9781611973402.43.
- A. Grzesik, T. Klimošová, M. Pilipczuk and M. Pilipczuk, "Polynomial-time algorithm for maximum weight independent set on $P_6$-free graphs", SODA (2019); arXiv:1707.05491v2.
- P. Gartland and D. Lokshtanov, "Independent set on $P_k$-free graphs in quasi-polynomial time", FOCS (2020); arXiv:2005.00690v1.
- M. Pilipczuk, M. Pilipczuk and P. Rzążewski, "Quasi-polynomial-time algorithm for independent set in $P_t$-free graphs via shrinking the space of induced paths", SOSA (2021); arXiv:2009.13494.
- N. Mazor and R. Pass, "Counting from Geographic Information Retrieval: An Elementary Refutation of ETH", *ECCC* TR26-347 (November 2026, unrefereed), [ECCC TR26-347](https://eccc.weizmann.ac.il/report/2026/347/).
- MIT Hardness Group, J. Brunner, E. D. Demaine, F. Frei, T. Gomez, M. Hecher, J. Li, J. Lynch, "ETH is Dead, Long Live SH", unrefereed preprint, [arXiv:2611.02650v2](https://arxiv.org/abs/2611.02650v2).
