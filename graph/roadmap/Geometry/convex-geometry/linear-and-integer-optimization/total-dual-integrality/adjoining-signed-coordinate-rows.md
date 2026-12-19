# Adjoining signed coordinate rows preserves total unimodularity

Let $R$ be a commutative ring and $I,K,J$ arbitrary index sets with decidable equality on $J$. Let $A\in R^{I\times J}$ be [totally unimodular](totally-unimodular-matrix.md) and let $B\in R^{K\times J}$. If $J$ is nonempty, suppose that for each $i\in K$ there is some $j\in J$ such that $B_{ij}\in\{-1,0,1\}$ and $B_{i\ell}=0$ for every $\ell\ne j$. Zero rows are allowed. If $J$ is empty there is no condition on $B$.

Then the matrix obtained by stacking $B$ below $A$, with row set $I\sqcup K$ and column set $J$, is totally unimodular.

## Sources

- Mathlib, [`Matrix.IsTotallyUnimodular.fromRows_unitlike`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/TotallyUnimodular.lean#L119-L124).
