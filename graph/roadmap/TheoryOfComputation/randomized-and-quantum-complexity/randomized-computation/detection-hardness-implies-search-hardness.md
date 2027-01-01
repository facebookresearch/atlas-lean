# Hardness of detecting a planted clique implies hardness of finding it

For $n\ge1$ and $1\le k\le n$ let $\mathcal G(n,1/2)$ be the uniform distribution on graphs with vertex set $\{1,\dots,n\}$, and let $\mathcal G(n,1/2,k)$ be the distribution of the [planted-clique graph](../../../GraphTheory/random-graphs/planted-clique/planted-clique-model.md) $G(n,1/2,S)$ for a set $S$ drawn uniformly among the $k$-subsets of $\{1,\dots,n\}$. An *efficient algorithm* is a probabilistic algorithm that receives the adjacency matrix of a graph on $n$ vertices and the number $k$ in unary, and halts after at most $p(n)$ steps for a polynomial $p$, as for the class [BPP](../../complexity-classes/time-and-space-complexity-classes/bpp.md); probabilities are taken over the graph and the random bits.

Let $k(n)$ satisfy $2\log_2n+3\le k(n)\le n$ for all large $n$. If an efficient algorithm $A$ finds the planted set with probability at least $\delta>0$ for all large $n$, then the efficient test $T$ that runs $A$ and accepts exactly when its output is a clique of $G$ with $k(n)$ vertices satisfies

$$
\Pr_{\mathcal G(n,1/2,k(n))}[T=1]-\Pr_{\mathcal G(n,1/2)}[T=1]\ \ge\ \delta-2^{-k(n)}
$$

for all large $n$. In particular, for $k(n)=\lfloor n^\beta\rfloor$ with $0<\beta<1/2$, [the detection conjecture](planted-clique-detection-conjecture.md) implies [the search conjecture](planted-clique-search-conjecture.md).

## Depends on

- [The planted clique search conjecture](planted-clique-search-conjecture.md), for the setting.
- [The planted clique detection conjecture](planted-clique-detection-conjecture.md), for the setting.

## Proof depends on

- [A uniform random graph has no clique of size 2 log₂ n + 3, except with small probability](few-large-cliques-in-a-random-graph.md)

## Expansion

A good expansion checks that the test runs in polynomial time when $A$ does.

## Sources

- The statement is derived here.
