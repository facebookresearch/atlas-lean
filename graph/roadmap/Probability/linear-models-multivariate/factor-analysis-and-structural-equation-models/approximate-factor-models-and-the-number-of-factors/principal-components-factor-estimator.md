# Principal-components estimator of the factors

In the [approximate factor model](approximate-factor-model.md), fix a number of factors $k < \min\{N, T\}$. Let $\bar\Lambda^k$ be the $N \times k$ matrix whose columns are $\sqrt{N}$ times orthonormal eigenvectors of the $N \times N$ matrix $X'X$ for its $k$ largest eigenvalues, counted with multiplicity, and let $\bar F^k = X \bar\Lambda^k / N$. The *principal-components estimator* of the factors is

$$
\hat F^k = \bar F^k (\bar F^{k\prime} \bar F^k / T)^{1/2},
$$

with the positive semidefinite square root. When eigenvalues are tied, $\hat F^k$ depends on the choice of eigenvectors; the definitions here apply to any such choice. The average squared residual with $k$ estimated factors is

$$
V(k, \hat F^k) = \min_{\Lambda} \frac{1}{NT} \sum_{i=1}^{N} \sum_{t=1}^{T} \bigl(X_{it} - \lambda_i^{k\prime} \hat F_t^k\bigr)^2,
$$

the minimum over $N \times k$ loading matrices $\Lambda = (\lambda_1^k, \dots, \lambda_N^k)'$.

## Depends on

- [Approximate factor model](approximate-factor-model.md)
- [Eigenvector of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)

## Proof depends on

None: this page defines objects and states no result that needs a proof.

## Sources

- J. Bai and S. Ng, "Determining the number of factors in approximate factor models", *Econometrica* 70(1):191–221, 2002, <https://doi.org/10.1111/1468-0262.00273>: Section 3 (the estimators $\bar F^k$ and $\hat F^k$) and equation (7) in Section 4.
