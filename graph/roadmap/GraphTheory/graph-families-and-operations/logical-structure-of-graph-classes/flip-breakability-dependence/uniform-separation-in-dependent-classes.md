# Uniform separation in monadically dependent graph classes

Let $\mathcal C$ be a class of simple undirected graphs. The graphs may be infinite, and the class need not be closed under induced subgraphs. Suppose it is monadically dependent: no first-order transduction from $\mathcal C$ produces every finite simple undirected graph. Then $\mathcal C$ is flip-breakable. For each integer radius $r\ge 0$, the bound on the number of parts of the flip depends only on $\mathcal C$ and $r$, not on the graph, the prescribed vertex set or the target size of the two separated subsets.

## Remarks

The source's claims beyond the statement above. Dreier, Mählmann and Toruńczyk (full version, Theorem 13.2, p. 78, and §4, p. 16; STOC 2024 edition, Theorem 2.3, p. 1553) also give an algorithm for fixed $\mathcal C,r$. For a finite $G\in\mathcal C$ given by its adjacency matrix and $W\subseteq V(G)$ it returns a $k_r$-flip of $G$ and two subsets of $W$ at distance greater than $r$ in that flip. Each has size at least $f_r(|W|)$ for an unbounded function $f_r:\mathbb N\to\mathbb N$. The bound $k_r$ and function depend only on $\mathcal C,r$. The time is $O_{\mathcal C,r}(|V(G)|^2)$ on a word RAM with logarithmic word size.

## Depends on

- [Monadic dependence of a graph class](../monadically-stable-and-monadically-dependent-classes.md)
- [First-order transductions of graph classes](../first-order-transduction-of-graph-classes.md)
- [Flip-breakability at every radius](flip-breakability.md)

## Proof depends on

- [Transducing finite graphs from induced obstructions](transductions-from-induced-obstructions.md)
- [Extracting induced obstructions from prepatterns](induced-obstructions-from-prepatterns.md)
- [Insulation in prepattern-free graph classes](insulation-without-prepatterns.md)
- [Flip-breakability by separating insulated column blocks](separating-blocks-of-insulated-columns.md)

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, [*Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*](https://arxiv.org/pdf/2403.15201v2), full version, arXiv:2403.15201v2 (2024), §1, Theorem 1.3, p. 5, §2, pp. 10–11 (overview), §4, pp. 15–16 (conventions), §13, Theorem 13.1(i)–(v), p. 77 and Theorem 13.2, p. 78, and §19.1, Definition 19.3, p. 106. Conference edition: [STOC 2024](https://doi.org/10.1145/3618260.3649739), pp. 1550–1560, read in the open copy in the [TU Wien repository](https://repositum.tuwien.at/handle/20.500.12708/208531): Definition 2.1 and Theorems 2.2–2.3, p. 1553.
