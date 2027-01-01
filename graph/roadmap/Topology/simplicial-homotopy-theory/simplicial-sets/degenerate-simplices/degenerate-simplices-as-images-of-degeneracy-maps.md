# Degenerate simplices as images of degeneracy maps

Let $X$ be a simplicial set. For each natural number $m$, let $X_m$ be its set of simplices in degree $m$ and write $[m]=\{0,\ldots,m\}$. Write $D_m(X)$ for the set of simplices obtained by pullback along an order-preserving map $[m]\to[k]$ for some natural number $k<m$ ([Pullback from a smaller ordinal](pullback-from-a-smaller-ordinal.md)).

For each natural number $n$ and each $i\in\{0,\ldots,n\}$, let $s_i:X_n\to X_{n+1}$ be the degeneracy map induced by the order-preserving surjection $[n+1]\to[n]$ identifying $i$ and $i+1$. The set of degenerate simplices in degree $n+1$ is

$$
D_{n+1}(X)=\bigcup_{i=0}^n s_i(X_n).
$$

## Sources

- Mathlib, [`SSet.degenerate_eq_iUnion_range_σ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/Degenerate.lean#L98-L113 "SSet.degenerate_eq_iUnion_range_σ"), with [the definition of degeneracy](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/Degenerate.lean#L35-L39 "SSet.degenerate"), [the ordinal surjection](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplexCategory/Basic.lean#L237-L239 "SimplexCategory.σ") and [the induced map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialObject/Basic.lean#L92-L94 "CategoryTheory.SimplicialObject.σ").
