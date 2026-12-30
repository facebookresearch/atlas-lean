# The block jackknife for averages of M-dependent sequences

Let $M \ge 0$ be an integer and let $(X_i)_{i \ge 0}$ be a sequence of random vectors in $\mathbb R^n$ that is $M$-dependent: for every $a$ the families $(X_i)_{i \le a}$ and $(X_i)_{i > a + M}$ are independent. Suppose that the sequence is second-order stationary with mean $\mu$ and covariances $\Gamma(h) = \operatorname{Cov}(X_0, X_h)$ for $h \ge 0$, let $\Gamma(-h) = \Gamma(h)^{\mathsf T}$, and suppose that $\mathbb E \bigl( X_i^{(r)} - \mu^{(r)} \bigr)^4 \le K$ for all $i$ and all coordinates $r$.

For integers $\ell \ge 1$ and $B \ge 2$ let $L = B \ell$, let $z_1, \dots, z_B$ be the means of the $B$ consecutive blocks of length $\ell$ of $X_0, \dots, X_{L - 1}$, and let $V_{B, \ell}$ be their [delete-one jackknife covariance](jack-cov.md). Let

$$
\Gamma = \sum_{|h| \le M} \Gamma(h), \qquad \Gamma_\ell = \sum_{|h| < \ell} \Bigl( 1 - \frac{|h|}{\ell} \Bigr) \Gamma(h) .
$$

1. For all entries $r, s$

    $$
    \Bigl( \mathbb E \bigl| (L V_{B, \ell} - \Gamma_\ell)_{rs} \bigr|^2 \Bigr)^{1/2} \le 6 (M + 1) \sqrt{\frac{3 K (2 M + 1)}{B}}, \qquad \bigl| (\Gamma_\ell - \Gamma)_{rs} \bigr| \le \frac1\ell \sum_{|h| \le M} |h| \, |\Gamma(h)_{rs}| .
    $$

2. The covariance of the average satisfies $L \operatorname{Cov} \bigl( \frac1L \sum_{i < L} X_i \bigr) = \Gamma_L \to \Gamma$ as $L \to \infty$. So if $B \to \infty$ and $\ell \to \infty$, then $L V_{B, \ell} \to \Gamma$ in mean square, and the jackknife estimates the covariance of the average.
3. If $\ell$ is fixed and $B \to \infty$, then $L V_{B, \ell} \to \Gamma_\ell$ in mean square, and $\Gamma_\ell$ is in general different from $\Gamma$. For independent $U_i$ with $\mathbb P(U_i = 1) = \mathbb P(U_i = 0) = \frac12$ and $X_i = U_i U_{i + 1}$ we have $M = 1$, $\Gamma = \frac5{16}$ and $\Gamma_\ell = \frac5{16} - \frac1{8 \ell}$.

## Depends on

- [Delete-one jackknife covariance](jack-cov.md)
- [Mean of block vectors](mean.md)

## Proof depends on

- [Jackknife covariance as a scaled sample covariance](jack-cov-eq.md)
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Expansion

First compare items 1 and 2 with the block jackknife for stationary sequences in H. R. Künsch, *The jackknife and the bootstrap for general stationary observations*, *Annals of Statistics* 17 (1989); the place is to be found. A good expansion bounds the fourth moments of the normalized block sums by a decomposition into $M + 1$ sums of independent terms, and then the variance of the mean of their products.

## Related topics

- [Strong consistency of the scaled block jackknife covariance](ae-tendsto-card-smul-jack-cov.md): the case of independent, identically distributed blocks

## Sources

The explicit bound for $M$-dependent sequences and its proof are derived here.
