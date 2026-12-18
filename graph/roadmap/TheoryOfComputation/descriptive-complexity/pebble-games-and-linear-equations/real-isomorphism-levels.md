# Integer and intermediate real levels of graph isomorphism

Let $G,H$ be finite simple graphs with nonempty vertex sets and adjacency matrices $A,B$, and let $k\ge2$. At the **integer level** $\mathrm{ISO}(k-1)$ the unknowns are nonnegative **real** weights $X_p$ for every set of at most $k-1$ vertex pairs. Require $X_{\varnothing}=1$, continuity and adjacency compatibility at every level $1\le\ell<k$. “Integer” describes the level, not the weights.

The **intermediate level** $\mathrm{ISO}(k-\tfrac12)$ allows sets of up to $k$ pairs. Require normalization, continuity through level $k$, and the same compatibility equations through level $k-1$. In particular it adds continuity, not adjacency compatibility, at the new level.

At level one, the singleton weights form a nonnegative matrix $X$ with every row and column sum one and $AX=XB$. The existence of such a matrix is **fractional isomorphism**; the original graph-isomorphism formulation requires a permutation matrix.

## Depends on

- [Continuity and adjacency equations for graph isomorphism](isomorphism-equations.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §§1, 4.1 (Definition 4.1), 5.1 and 5.1.1, displayed systems on pp. 21 and 23.
