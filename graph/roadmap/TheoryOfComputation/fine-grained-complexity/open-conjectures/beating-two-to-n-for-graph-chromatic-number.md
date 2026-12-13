# Breaking the 2^n Barrier for Exact Graph Coloring

It is open whether the chromatic number of an $n$-vertex graph can be computed in time $O((2-\varepsilon)^n)$ for a constant $\varepsilon > 0$; the inclusion-exclusion algorithm of Björklund, Husfeldt and Koivisto takes time $2^n$ up to polynomial factors, and no faster algorithm is known for general graphs.

The input is a finite simple undirected graph $G = (V, E)$ with $|V| = n$, given by its adjacency matrix. Its chromatic number $\chi(G)$ is the least $k \ge 0$ such that $V$ is a union of $k$ independent sets ($\chi(G) = 0$ exactly when $n = 0$).

**Question.** Is there a constant $\varepsilon > 0$ and an algorithm, deterministic or bounded-error randomized, that computes $\chi(G)$ for every graph $G$ on $n$ vertices in time $O((2-\varepsilon)^n)$?

A weaker form, posed by Zamir as an open problem, asks for every fixed $k$ an $\varepsilon_k > 0$ and an $O((2-\varepsilon_k)^n)$-time algorithm deciding $\chi(G) \le k$. A positive answer to the question above gives the weaker form for all $k$ with a uniform $\varepsilon$.

## Depends on

- [GRAPH k-COLORABILITY as a decision problem](../../np-completeness/graph-coloring-and-partitioning/graph-coloring/fixed-kcolorability-dec.md)

## Proof depends on

None.

## What would settle it

An $O((2-\varepsilon)^n)$-time algorithm for $\chi$ settles it positively; an algorithm for $k$-coloring with a uniform $\varepsilon$ for all $k$ would essentially suffice. A proof that no such algorithm exists implies $\mathsf{P} \ne \mathsf{NP}$, so a negative answer would be conditional, from a fine-grained hypothesis.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Björklund, Husfeldt and Koivisto compute $\chi(G)$ in time $2^n \cdot \mathrm{poly}(n)$. For $k = 3$ and $k = 4$ faster $k$-coloring algorithms are known, and Zamir gives $O((2-\varepsilon)^n)$ algorithms for $5$- and $6$-coloring and for the chromatic number of graphs in which a constant fraction of the vertices have bounded degree; for $\chi$ in general (unbounded number of colors), no $(2-\varepsilon)^n$ algorithm appears in the cited sources. In October–December 2026, unrefereed preprints refuting ETH via $2^{o(n)}$-time `#k-SAT` algorithms (including Mazor and Pass, ECCC TR26-347, and Kundu et al., arXiv:2612.03668v1) imply $2^{o(n)}$-time algorithms for $k$-coloring for every fixed $k$, while computing the general chromatic number $\chi(G)$ remains open.

## Sources

- A. Björklund, T. Husfeldt, M. Koivisto, "Set partitioning via inclusion-exclusion", *SIAM Journal on Computing* 39(2) (2009) 546-563, [doi:10.1137/070683933](https://doi.org/10.1137/070683933).
- O. Zamir, "Breaking the 2^n barrier for 5-coloring and 6-coloring", *ICALP 2021*, LIPIcs 198, 113:1-113:20, [doi:10.4230/LIPIcs.ICALP.2021.113](https://doi.org/10.4230/LIPIcs.ICALP.2021.113); full version arXiv:2007.10790v2. Open Problems 1 and 2 of the introduction.
- T. Husfeldt, "Graph colouring algorithms", in *Topics in Chromatic Graph Theory*, Cambridge University Press (2015); arXiv:1505.05825v1.
- N. Mazor and R. Pass, "Counting from Geographic Information Retrieval: An Elementary Refutation of ETH", *ECCC* TR26-347 (November 2026, unrefereed), [ECCC TR26-347](https://eccc.weizmann.ac.il/report/2026/347/).
- M. Kundu, F. Panolan, S. Saurabh, J. Xue, M. Zehavi, "After ETH: Foundations of Subexponential Parameterized Algorithms", unrefereed preprint, [arXiv:2612.03668v1](https://arxiv.org/abs/2612.03668v1).
