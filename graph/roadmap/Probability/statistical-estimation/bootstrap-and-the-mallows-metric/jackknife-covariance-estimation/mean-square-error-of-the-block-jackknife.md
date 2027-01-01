# Mean-square error of the block jackknife for M-dependent sequences

Let $M\ge0$ be an integer and let $(X_i)_{i\ge0}$ be an [$M$-dependent](m-dependent-sequence.md), second-order stationary sequence of random vectors in $\mathbb R^n$ with mean $\mu$ and covariances $\Gamma(h)=\operatorname{Cov}(X_0,X_h)$ for $h\ge0$, $\Gamma(-h)=\Gamma(h)^{\mathsf T}$. Suppose that $\mathbb E\bigl(X_i^{(r)}-\mu^{(r)}\bigr)^4\le K$ for all $i$ and all coordinates $r$.

For integers $\ell\ge1$ and $B\ge2$ let $L=B\ell$, let $z_1,\ldots,z_B$ be the means of the $B$ consecutive blocks of length $\ell$ of $X_0,\ldots,X_{L-1}$, and let $V_{B,\ell}$ be their [delete-one jackknife covariance](jack-cov.md). With

$$
\Gamma_\ell=\sum_{|h|<\ell}\Bigl(1-\frac{|h|}{\ell}\Bigr)\Gamma(h)
$$

all entries $r,s$ satisfy

$$
\Bigl(\mathbb E\bigl|(LV_{B,\ell}-\Gamma_\ell)_{rs}\bigr|^2\Bigr)^{1/2}\le6(M+1)\sqrt{\frac{3K(2M+1)}{B}} .
$$

The bound does not depend on the block length $\ell$.

## Depends on

- [M-dependent sequence](m-dependent-sequence.md)
- [Delete-one jackknife covariance](jack-cov.md)
- [Mean of block vectors](mean.md)

## Proof depends on

- [Jackknife covariance as a scaled sample covariance](jack-cov-eq.md)
- [Covariance of averages of a stationary M-dependent sequence](covariance-of-averages-of-m-dependent-stationary-sequences.md), for the covariance of one block mean
- [Fourth moment of a sum of M-dependent variables](fourth-moment-of-a-sum-of-m-dependent-variables.md), for one block and for the whole sum
- [Measurable functions of independent random variables are independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md), for the centred coordinates of the vectors and for the products of block sums
- [Variance of a finite sum](../../../moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md), for the mean of the products of block sums
- [Covariance and correlation of independent variables](../../../moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md), for the products of distant blocks
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md), for $p=2$
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md), for $p=q=2$

## Expansion

First compare the statement with the block jackknife for stationary sequences in the cited article; the place is to be found. The proof writes $LV_{B,\ell}$ as the sample covariance of the $B$ normalized block sums and bounds three terms: the mean of their products, the product of their means, and the factor $B/(B-1)$.

## Related topics

- [Strong consistency of the scaled block jackknife covariance](ae-tendsto-card-smul-jack-cov.md): the case of independent, identically distributed blocks

## Sources

- H. R. Künsch, *The jackknife and the bootstrap for general stationary observations*, Annals of Statistics 17 (1989), 1217–1241, [doi:10.1214/aos/1176347265](https://doi.org/10.1214/aos/1176347265), for the block jackknife of stationary sequences, as background (not read; unverified).

The explicit bound and its proof are derived here.
