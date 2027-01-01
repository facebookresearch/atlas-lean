# Principal-components estimator of the factors

For a real $T \times N$ matrix $X$, fix a number of factors $k$. Let $\bar\Lambda^k$ be the $N \times k$ matrix whose columns are $\sqrt{N}$ times orthonormal eigenvectors of the $N \times N$ matrix $X'X$ for its $k$ largest eigenvalues, counted with multiplicity, and let $\bar F^k = X \bar\Lambda^k / N$. The *principal-components estimator* of the factors is

$$
\hat F^k = \bar F^k (\bar F^{k\prime} \bar F^k / T)^{1/2},
$$

with the positive semidefinite square root. When eigenvalues are tied, $\hat F^k$ depends on the choice of eigenvectors; the definitions here apply to any such choice.

## Sources

- J. Bai and S. Ng, "Determining the number of factors in approximate factor models", *Econometrica* 70(1):191–221, 2002, <https://doi.org/10.1111/1468-0262.00273>: Section 3 (the estimators $\bar F^k$ and $\hat F^k$) and equation (7) in Section 4.
