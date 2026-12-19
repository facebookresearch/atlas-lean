# Coefficients of the characteristic polynomial are signed sums of principal minors

Let $R$ be a commutative ring, let $M$ be a square matrix over $R$ whose rows and columns are indexed by a finite set $N$ with $n$ elements, and let $\chi_M(X)=\det(XI-M)$ be its characteristic polynomial. For every natural number $k\le n$, the coefficient of $X^{n-k}$ in $\chi_M$ is

$$(-1)^k\sum_{S\subseteq N,\ |S|=k}\det M_{S},$$

where $M_S$ is the principal submatrix of $M$ with rows and columns indexed by $S$, so that $\det M_S$ is a $k\times k$ principal minor of $M$. For $k=0$ the sum has the single term $S=\emptyset$, and the determinant of the empty matrix is $1$.

## Sources

- C.-K. Li and F. Zhang, [*Eigenvalue Continuity and Geršgorin's Theorem*](https://doi.org/10.13001/ela.2019.5179), *Electronic Journal of Linear Algebra* 35 (2019), pp. 619–625, §2, p. 621: for an $n\times n$ complex matrix, the coefficient of $z^{n-j}$ in $\det(zI-A)$ is $(-1)^j$ times the sum of its $j\times j$ principal minors.
