# Existence and uniqueness of the free uniform spanning forest law

Let $G$ be an infinite connected locally finite simple graph, with edge set $E(G)$. Let $H_1\subseteq H_2\subseteq\cdots$ be finite nonempty connected subgraphs exhausting $G$. They need not be induced. Give each spanning tree of $H_n$ the same probability, and view it as an edge configuration on $E(G)$ by declaring all edges outside $H_n$ absent. Do not identify boundary vertices.

There is a unique probability measure $\mu_G$ on the product space $\{0,1\}^{E(G)}$ such that, for every such exhaustion and every pair of disjoint finite sets $A,B\subseteq E(G)$,

$$
\lim_{n\to\infty}\mathbb P\bigl(A\subseteq T_n,\ B\cap T_n=\varnothing\bigr)
=\mu_G\{F:A\subseteq F,\ B\cap F=\varnothing\},
$$

where $T_n$ has the uniform spanning tree law of $H_n$. The limiting law does not depend on the exhaustion and is supported on spanning forests of $G$. It is the free uniform spanning forest law.

## Depends on

- [Connected exhaustion](../free-spanning-forests/is-connected-exhaustion.md)
- [Spanning trees of a finite subgraph](../free-spanning-forests/spanning-trees.md)
- [Finite cylinder](../free-spanning-forests/edge-cylinder.md)
- [Finite cylinder probability](../free-spanning-forests/cylinder-probability.md)

## Proof depends on

- [Spanning-tree inclusion probabilities decrease under network enlargement](spanning-tree-inclusion-under-network-enlargement.md)
- [Kolmogorov extension theorem](../../foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)

## Sources

- R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016, [§10.1, pp. 339–342](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf#page=356), Eq. (10.1) and the following paragraphs on p. 340 for elementary cylinder limits, existence, uniqueness, and support; Exercise 10.1 on p. 342 for independence of the exhaustion.
- I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning forests*, Ann. Probab. 29 (2001), 1–65, [§5, p. 14](https://doi.org/10.1214/aop/1008956321), for existence, uniqueness, support, and the exhaustion-independence argument for the induced-exhaustion version.
