# Bartlett decomposition of the Wishart distribution

The Cholesky factor of a standard Wishart matrix has independent entries, chi-distributed on the diagonal and standard normal below it, which makes many Wishart computations, including determinants, explicit.

**Theorem (Bartlett decomposition).** Let $m \ge p$ be an integer and $A \sim W_p(m, I_p)$, and write $A = T T^\top$ with $T$ lower triangular with positive diagonal entries (the Cholesky factorization, which exists almost surely). Then the entries $t_{ij}$, $1 \le j \le i \le p$, are independent, with

$$
t_{ii}^2 \sim \chi^2_{m - i + 1} \quad (1 \le i \le p), \qquad t_{ij} \sim N(0, 1) \quad (1 \le j < i \le p).
$$

Consequently $\det A = \prod_{i=1}^p t_{ii}^2$ is distributed as a product of independent $\chi^2_{m - i + 1}$ variables. For $A \sim W_p(m, \Sigma)$ with $\Sigma$ positive definite one has $A \overset{d}{=} \Sigma^{1/2} T T^\top \Sigma^{1/2}$ with $T$ as above (the standard factor, not the Cholesky factor of $A$), so $\det A$ is distributed as $\det\Sigma$ times an independent product of $\chi^2_{m - i + 1}$ variables, $i = 1, \dots, p$.

## Expansion

The node needs: the representation $A = Z^\top Z$ with $Z$ an $m \times p$ matrix of i.i.d. standard normals; Gram–Schmidt orthonormalization of the columns of $Z$, giving $Z = QT^\top$ with $Q$ having orthonormal columns; the rotational invariance of the standard normal matrix, which makes $t_{ij}$ ($j < i$) the coordinates of the $i$-th column along previously constructed orthonormal directions (standard normal) and $t_{ii}$ the norm of its projection onto an $(m - i + 1)$-dimensional orthogonal complement (chi with $m - i + 1$ degrees of freedom); and conditional independence arguments yielding full independence.

## Depends on

- [Matrix Law](../../linear-models-multivariate/finite-real-wishart-matrices/matrix-law.md)

## Proof depends on

- [Matrix Law](../../linear-models-multivariate/finite-real-wishart-matrices/matrix-law.md)
- [Rank criterion](../../linear-models-multivariate/cochran-s-theorem/cochran-rank-criterion.md)

## Sources

- R. J. Muirhead, "Aspects of Multivariate Statistical Theory", *Wiley*, 1982, Theorem 3.2.14, <https://doi.org/10.1002/9780470316559>.
- M. S. Bartlett, "On the theory of statistical regression", *Proceedings of the Royal Society of Edinburgh*, 1933, Section 4, <https://doi.org/10.1017/s0370164600015637>.
