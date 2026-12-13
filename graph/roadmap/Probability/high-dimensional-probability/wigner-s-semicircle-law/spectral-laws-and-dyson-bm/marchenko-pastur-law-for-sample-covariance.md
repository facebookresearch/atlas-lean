# Marchenko–Pastur theorem for sample covariance matrices

If $X_n$ is a $p_n \times n$ matrix of i.i.d. centered entries with variance $1$ and $p_n / n \to c \in (0, \infty)$, then the empirical spectral distribution of $S_n = n^{-1} X_n X_n^*$ converges almost surely weakly to the Marchenko–Pastur law $\mu_c$.

Let $(X_{ij})_{i, j \ge 1}$ be an infinite array of i.i.d. complex (or real) random variables with $\mathbb{E}[X_{11}] = 0$ and $\mathbb{E}[|X_{11}|^2] = 1$. For each $n \ge 1$, let $p_n \ge 1$ be an integer sequence with $p_n / n \to c \in (0, \infty)$, let $X_n = (X_{ij})_{1 \le i \le p_n,\, 1 \le j \le n}$, and form the $p_n \times p_n$ Hermitian sample covariance matrix

$$
S_n := \frac{1}{n} X_n X_n^*.
$$

Let $\mu_{S_n} = p_n^{-1} \sum_{i=1}^{p_n} \delta_{\lambda_i(S_n)}$ be the empirical spectral measure of $S_n$. Then almost surely as $n \to \infty$, $\mu_{S_n}$ converges weakly to the Marchenko–Pastur distribution $\mu_c$. The Stieltjes-transform proof uses rank-one Sherman–Morrison resolvent updates across the $n$ columns of $X_n$ to derive the self-consistent equation $m(z) = (-z + (1 + c m(z))^{-1})^{-1}$.

## Depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)
- [Marchenko–Pastur distribution and its Stieltjes transform](marchenko-pastur-distribution.md)

## Proof depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)
- [Stieltjes inversion formula](stieltjes-perron-inversion-and-weak-convergence.md)
- [Stieltjes transforms and weak convergence](stieltjes-transform-weak-convergence-criterion.md)
- [Marchenko–Pastur distribution and its Stieltjes transform](marchenko-pastur-distribution.md)

## Sources

- Z. Bai and J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*, 2nd ed., Springer Series in Statistics, Springer (2010), [Springer](https://link.springer.com/book/10.1007/978-1-4419-0661-8), Chapter 3, Theorem 3.6 and Section 3.3 (pp. 44–56).
- V. A. Marchenko and L. A. Pastur, *Distribution of eigenvalues for some sets of random matrices*, Mat. Sb. (N.S.) 72 (1967), 507–536, [Math. USSR Sb. translation](https://doi.org/10.1070/SM1967v001n04ABEH001994).
