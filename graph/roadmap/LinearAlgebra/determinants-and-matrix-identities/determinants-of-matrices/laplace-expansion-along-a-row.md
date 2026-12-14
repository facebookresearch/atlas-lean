# Laplace expansion of a determinant along a row

Let $R$ be a commutative ring, $n\ge0$, and let $A$ be an $(n+1)\times(n+1)$ matrix over $R$ with rows and columns indexed by $0,\dots,n$. For every row index $i$,

$$
\det A=\sum_{j=0}^{n}(-1)^{i+j}A_{ij}\,\det A^{(i,j)},
$$

where $A^{(i,j)}$ is the $n\times n$ matrix obtained from $A$ by deleting row $i$ and column $j$.

## Sources

- [Mathlib, `Matrix.det_succ_row`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L798 "Matrix.det_succ_row").
