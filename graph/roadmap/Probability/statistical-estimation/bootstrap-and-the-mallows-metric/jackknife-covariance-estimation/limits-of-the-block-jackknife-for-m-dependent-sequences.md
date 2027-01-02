# Limits of the block jackknife for M-dependent sequences

Let $(X_i)_{i\ge0}$, $M$, $\Gamma(h)$, $K$, and for $\ell\ge1$ and $B\ge2$ also $L=B\ell$, $V_{B,\ell}$ and $\Gamma_\ell$ be as on the page on the [mean-square error of the block jackknife](mean-square-error-of-the-block-jackknife.md): the sequence is $M$-dependent and second-order stationary with covariances $\Gamma(h)$ and fourth central moments of the coordinates at most $K$, and $V_{B,\ell}$ is the delete-one jackknife covariance of the means of $B$ consecutive blocks of length $\ell$. Let $\Gamma=\sum_{|h|\le M}\Gamma(h)$.

1. If $B\to\infty$ and $\ell\to\infty$, then $LV_{B,\ell}\to\Gamma$ in mean square, entry by entry, and $L\operatorname{Cov}\bigl(\frac1L\sum_{i<L}X_i\bigr)\to\Gamma$. So $V_{B,\ell}$ estimates the covariance of the average, with an error that is small compared with $1/L$.
2. If $\ell$ is fixed and $B\to\infty$, then $LV_{B,\ell}\to\Gamma_\ell$ in mean square, entry by entry, while the covariance of the average, multiplied by $L$, tends to $\Gamma$.
3. The two limits differ in general. For independent $U_i$ with $\mathbb P(U_i=1)=\mathbb P(U_i=0)=\frac12$ and $X_i=U_iU_{i+1}$ the hypotheses hold with $M=1$, and $\Gamma=\frac5{16}$ and $\Gamma_\ell=\frac5{16}-\frac1{8\ell}$ for every $\ell\ge1$.

## Depends on

- [M-dependent sequence](m-dependent-sequence.md)
- [Mean-square error of the block jackknife for M-dependent sequences](mean-square-error-of-the-block-jackknife.md), for the setting
- [Delete-one jackknife covariance](jack-cov.md)

## Proof depends on

- [Mean-square error of the block jackknife for M-dependent sequences](mean-square-error-of-the-block-jackknife.md)
- [Covariance of averages of a stationary M-dependent sequence](covariance-of-averages-of-m-dependent-stationary-sequences.md)
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md), for $p=2$
- [Independent tuples on disjoint index sets](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independent-tuples-on-disjoint-index-sets.md), for the two separated groups of $U_j$ in the example
- [Measurable functions of independent random variables are independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md), for the products $U_iU_{i+1}$ in the example

## Expansion

First compare items 1 and 2 with the consistency of the block jackknife in the cited article; the place is to be found. The limits follow from the two linked bounds, and the example is a direct computation.

## Related topics

- [Strong consistency of the scaled block jackknife covariance](ae-tendsto-card-smul-jack-cov.md): the case of independent, identically distributed blocks

## Sources

- H. R. Künsch, *The jackknife and the bootstrap for general stationary observations*, Annals of Statistics 17 (1989), 1217–1241, [doi:10.1214/aos/1176347265](https://doi.org/10.1214/aos/1176347265), for the block jackknife of stationary sequences, as background (not read; unverified).

The statements for $M$-dependent sequences, the example and their proofs are derived here.
