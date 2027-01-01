# Detection of a planted clique in quasi-polynomial time

For $n\ge1$ and $1\le k\le n$ let $\mathcal G(n,1/2)$ be the uniform distribution on graphs with vertex set $\{1,\dots,n\}$, and let $\mathcal G(n,1/2,k)$ be the distribution of the [planted-clique graph](../../../GraphTheory/random-graphs/planted-clique/planted-clique-model.md) $G(n,1/2,S)$ for a set $S$ drawn uniformly among the $k$-subsets of $\{1,\dots,n\}$. An *efficient algorithm* is a probabilistic algorithm that receives the adjacency matrix of a graph on $n$ vertices and the number $k$ in unary, and halts after at most $p(n)$ steps for a polynomial $p$, as for the class [BPP](../../complexity-classes/time-and-space-complexity-classes/bpp.md); probabilities are taken over the graph and the random bits. Let $m(n)=\lceil2\log_2n\rceil+3$.

The test that accepts a graph $G$ on $n$ vertices exactly when $G$ has a clique with $m(n)$ vertices can be computed in time $n^{m(n)+O(1)}$, which is $2^{O((\log n)^2)}$. For every $k$ with $m(n)\le k\le n$ it accepts every graph in the support of $\mathcal G(n,1/2,k)$ and accepts a graph drawn from $\mathcal G(n,1/2)$ with probability at most $2^{-m(n)}\le n^{-2}/8$. So its advantage is at least $1-n^{-2}/8$.

## Depends on

- [Planted clique model, search and detection problems](../../../GraphTheory/random-graphs/planted-clique/planted-clique-model.md)

## Proof depends on

- [A uniform random graph has no clique of size 2 log₂ n + 3, except with small probability](few-large-cliques-in-a-random-graph.md)

## Expansion

A good expansion bounds the running time of the enumeration of the $m(n)$-subsets with a fixed machine model.

## Sources

- The statement is derived here.
