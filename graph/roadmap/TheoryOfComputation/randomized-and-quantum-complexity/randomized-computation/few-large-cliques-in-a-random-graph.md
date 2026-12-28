# A uniform random graph has no clique of size 2 log₂ n + 3, except with small probability

Let $n\ge1$ and let $G$ be drawn from the uniform distribution on graphs with vertex set $\{1,\dots,n\}$, in which each pair is an edge independently with probability $1/2$. For every integer $m$ with $m\ge2\log_2n+3$,

$$
\Pr\bigl[G\text{ has a clique with }m\text{ vertices}\bigr]\le\binom nm2^{-\binom m2}\le2^{-m}.
$$

## Depends on

- [Planted clique model, search and detection problems](../../../GraphTheory/random-graphs/planted-clique/planted-clique-model.md), for the uniform random graph.

## Expansion

A good expansion states the first inequality, a union bound over the $m$-subsets, separately from the estimate of the binomial term.

## Sources

- The statement is derived here.
