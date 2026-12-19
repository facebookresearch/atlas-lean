# Monadic dependence through bounded monadic shattering

Let $\mathcal C$ be a class of simple undirected graphs. Then $\mathcal C$ is monadically dependent, that is, it does not [transduce](../first-order-transduction-of-graph-classes.md) the class of all finite graphs, if and only if the following holds. For every first-order formula $\varphi(x, y)$ over the signature of coloured graphs there is a number $m\in\mathbb N$ such that $\varphi$ [monadically shatters](monadic-shattering.md) no set of $m$ vertices in any graph of $\mathcal C$. The graphs of $\mathcal C$ may be infinite, and $\mathcal C$ need not be closed under taking induced subgraphs.

## Depends on

- [Shattering a vertex set by a formula](monadic-shattering.md)
- [Monadic dependence of a graph class](../monadically-stable-and-monadically-dependent-classes.md)
- [First-order transductions of graph classes](../first-order-transduction-of-graph-classes.md)

## Proof depends on

- Baldwin and Shelah's characterization of monadic dependence, which the source cites for this statement (J. T. Baldwin and S. Shelah, *Second-order quantifiers and the complexity of theories*, Notre Dame Journal of Formal Logic 26(3), 1985, 229–303 (not read; unverified); see Sources).

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, *Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*, [STOC 2024](https://doi.org/10.1145/3618260.3649739), pp. 1550–1560, Section 4, Fact 4.2 (p. 1557), and Section 1, paragraph “Monadic Dependence” (p. 1552, monadic dependence as not transducing all graphs); [full version](https://arxiv.org/abs/2403.15201v2), Section 1, paragraph “Monadic Dependence” (p. 3), Section 4, paragraph “Graphs” (p. 15, graphs need not be finite), Section 8.2, Fact 8.9 (p. 31), and Section 19.1, Definition 19.3 (p. 106, monadic dependence as not transducing the class of all finite graphs). Both versions state the fact without proof and attribute it to J. T. Baldwin and S. Shelah, *Second-order quantifiers and the complexity of theories*, Notre Dame Journal of Formal Logic 26(3), 1985, 229–303 (not read; unverified).
