# Totally unimodular matrix

Let $R$ be a commutative ring and $A$ a matrix over $R$ with arbitrary row and column index sets $I$ and $J$. The matrix $A$ is **totally unimodular** if, for every integer $k\ge 0$ and every pair of injective maps $r:\{1,\ldots,k\}\to I$ and $s:\{1,\ldots,k\}\to J$,

$$
\det\bigl(A_{r(i),s(j)}\bigr)_{1\le i,j\le k}\in\{-1,0,1\}\subseteq R.
$$

The rows and columns need not be consecutive. The empty submatrix has determinant $1$.

## Sources

- Mathlib, [`Matrix.IsTotallyUnimodular`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/TotallyUnimodular.lean#L35-L39).
