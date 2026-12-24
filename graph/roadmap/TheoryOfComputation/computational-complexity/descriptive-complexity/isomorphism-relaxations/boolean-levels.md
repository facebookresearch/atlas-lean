# Integer-indexed Boolean levels for graph isomorphism

Let $k\ge 2$ be an integer and $G,H$ finite nonempty simple undirected graphs with vertex
sets $U,V$. In $\mathrm{B\text{-}ISO}(k-1)$ use bits $X_p$ for sets $p\subseteq U\times V$
of size less than $k$. Read sums as OR and products as AND.

- Require $X_\varnothing=1$ and $\mathrm{Cont}(\ell)$ for $1\le\ell<k$.
- Require both $\mathrm{Comp}(\ell)$ and $\mathrm{Comp}^c(\ell)$ for $1\le\ell<k$, testing
  edges and edges of the loop-free complements.
- Impose $\mathrm{Match}(2)$ on two-pair indices: $X_p=0$ if the two pairs agree in exactly
  one coordinate. At level one there are no two-pair indices.

At level $\ell$ the set to be extended has size $\ell-1$. The extension is by set union,
so a pair already present leaves that set unchanged.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Continuity and compatibility equations](level-equations.md)
- [Boolean isomorphism and the system B-ISO](boolean-isomorphism.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §5, p. 21, definition of the level index; §5.3, p. 47, level labels and Match(2) in B-ISO(k − 1), and p. 51, variable range in Lemma 5.24 and continuity range in the proof of Theorem 5.21.
