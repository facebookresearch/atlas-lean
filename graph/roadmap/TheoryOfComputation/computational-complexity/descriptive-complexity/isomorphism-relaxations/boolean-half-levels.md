# Intermediate Boolean levels for graph isomorphism

For an integer $k\ge 2$ and finite nonempty simple undirected graphs with vertex sets $U,V$,
$\mathrm{B\text{-}ISO}(k-\tfrac12)$ has a bit $X_p$ for every $p\subseteq U\times V$
of size at most $k$. With OR as sum and AND as product, require:

- $\mathrm{Cont}(\ell)$ for $0\le\ell\le k$, including $X_\varnothing=1$;
- $\mathrm{Match}(2)$: a two-pair index gets zero if the pairs agree in exactly one coordinate;
- $\mathrm{Comp}(\ell)$ and $\mathrm{Comp}^c(\ell)$ for $1\le\ell<k$.

Thus continuity reaches level $k$ but compatibility for both edges and complement edges ends
at level $k-1$.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Continuity and compatibility equations](level-equations.md)
- [Integer-indexed Boolean levels for graph isomorphism](boolean-levels.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §5.3, p. 47, B-ISO display and the sentence specifying B-ISO(k − 1/2); p. 50, proof of Theorem 5.20.
