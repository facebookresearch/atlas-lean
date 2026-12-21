# Correctness of Bird's determinant algorithm

Let $A$ be the $n$-by-$n$ matrix obtained by reading an array of $n^2$ entries over a commutative ring in row-major order, with indices starting at zero. Bird’s algorithm sets $F_0=A$ and $F_{t+1}=\mu(F_t)A$. The matrix $\mu(F)$ is zero below the diagonal, agrees with $F$ above it, and has diagonal entry $-\sum_{j=k+1}^{n-1}F_{jj}$ in row $k$ (an empty sum is zero). For $n\geq1$ the algorithm returns $(-1)^{n-1}(F_{n-1})_{00}$; for $n=0$ it returns $1$. In either case the result is $\det A$.

## Idea

Each step uses only ring operations, never division, so the recurrence works over any commutative ring. Computing each matrix once takes $O(n^4)$ ring operations overall. Bird’s equation (1) explains why: entry $(i,j)$ of $F_t$ is $(-1)^t$ times a sum of minors, formed by extending row $i$ and column $j$ by the same increasing list of $t$ indices greater than $i$. For $t=n-1$ and $i=j=0$, only the full determinant remains, with the sign cancelled by the final factor.

## Statements

- [The array result equals the matrix determinant](the-array-result-equals-the-matrix-determinant.md)
