# Variance and relative error of the Rademacher trace estimator

Let $A = (a_{ij})$ be a nonzero real symmetric positive semidefinite $n \times n$ matrix, let $k \ge 1$, and let $\bar X_k = \frac1k \sum_{b=1}^k z_b^{\mathsf T} A z_b$ be [Hutchinson's randomized trace estimator](../../../Biology/statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit/hutchinson-randomized-trace-estimator.md) with $k$ independent probe vectors $z_b$ whose coordinates are independent and uniform on $\{\pm 1\}$ (Rademacher probes). Then

$$\operatorname{Var} \bar X_k = \frac4k \sum_{i<j} a_{ij}^2 < \frac2k \|A\|_F^2 \le \frac2k \|A\|_2 \operatorname{tr} A,$$

where $\frac2k\|A\|_F^2 = \frac2k\operatorname{tr}(A^2)$ is the variance of the same estimator with standard normal probes. Consequently, with the intrinsic dimension $r = \operatorname{tr} A / \|A\|_2$, which satisfies $1 \le r \le \operatorname{rank} A$, for every $t > 0$

$$\Pr\bigl(|\bar X_k - \operatorname{tr} A| \ge t \operatorname{tr} A\bigr) \le \frac{2}{k\, r\, t^2},$$

and the same bound holds for standard normal probes. So both estimators are relatively most accurate for matrices with many eigenvalues comparable to the largest, and Rademacher probes always have the smaller variance of the two.

Proof: the estimator is unbiased (the linked page), and by independence of the $k$ samples its variance is that of one sample divided by $k$. Since $z_i^2 = 1$, one sample is $\operatorname{tr} A + 2\sum_{i<j} a_{ij} z_i z_j$, and the products $z_i z_j$, $i < j$, have variance $1$ and are pairwise uncorrelated, so its variance is $4\sum_{i<j} a_{ij}^2$. Next $\|A\|_F^2 = \sum_i a_{ii}^2 + 2\sum_{i<j} a_{ij}^2$, where $\sum_i a_{ii}^2 > 0$ because a nonzero positive semidefinite matrix has a positive diagonal entry. In an orthonormal eigenbasis $\|A\|_F^2 = \sum_i \lambda_i^2 \le \lambda_{\max} \sum_i \lambda_i = \|A\|_2 \operatorname{tr} A$. Chebyshev's inequality with $c = t \operatorname{tr} A$ gives the tail bound.

## Depends on

- [Hutchinson's randomized trace estimator](../../../Biology/statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit/hutchinson-randomized-trace-estimator.md)

## Proof depends on

- [Chebyshev's inequality](../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Spectral theorem for normal matrices](../../eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)

## Related topics

- [Randomized range finder](../randomized-range-finder/README.md)
- [Randomized Kaczmarz method converges in expectation](randomized-kaczmarz-converges-in-expectation.md)
- [Matrix concentration inequalities](../../../Probability/concentration-inequalities/matrix-concentration-inequalities/README.md): sharper tail bounds for randomized matrix algorithms.

## Sources

- P.-G. Martinsson and J. A. Tropp, Randomized numerical linear algebra: foundations and algorithms, *Acta Numerica* 29 (2020), 403–572, <https://doi.org/10.1017/S0962492920000021>; preprint arXiv:2002.01387v3 (2021), Section 4, Trace estimation by sampling, for positive semidefinite input matrices: Section 4.2, (4.1)–(4.3), Algorithm 1, Example 4.1 (Girard, standard normal probes) and Example 4.2 (Hutchinson, Rademacher probes, $\operatorname{Var}\bar X_k = \frac4k\sum_{i<j}|a_{ij}|^2 < \frac2k\|A\|_F^2 \le \frac2k\|A\|\operatorname{tr}(A)$), and Section 4.3, (4.4) and Example 4.4 (the relative error bound through the intrinsic dimension (2.1)). <https://arxiv.org/abs/2002.01387>
- M. F. Hutchinson, A stochastic estimator of the trace of the influence matrix for Laplacian smoothing splines, *Comm. Statist. Simulation Comput.* 18 (1989), 1059–1076, <https://doi.org/10.1080/03610918908812806> (the Rademacher estimator).
