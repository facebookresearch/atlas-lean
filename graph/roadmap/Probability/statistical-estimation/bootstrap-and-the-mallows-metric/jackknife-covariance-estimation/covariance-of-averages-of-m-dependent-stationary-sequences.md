# Covariance of averages of a stationary M-dependent sequence

Let $M\ge0$ be an integer and let $(X_i)_{i\ge0}$ be an [$M$-dependent](m-dependent-sequence.md) sequence of random vectors in $\mathbb R^n$ with finite second moments that is second-order stationary: the mean of $X_i$ does not depend on $i$, and $\operatorname{Cov}(X_i,X_{i+h})=\Gamma(h)$ for all $i,h\ge0$. Put $\Gamma(-h)=\Gamma(h)^{\mathsf T}$ for $h\ge0$, and

$$
\Gamma=\sum_{|h|\le M}\Gamma(h),\qquad \Gamma_\ell=\sum_{|h|<\ell}\Bigl(1-\frac{|h|}{\ell}\Bigr)\Gamma(h)\qquad(\ell\ge1).
$$

For all $a\ge0$ and $\ell\ge1$ the average of $\ell$ consecutive terms satisfies

$$
\ell\operatorname{Cov}\Bigl(\frac1\ell\sum_{i=a}^{a+\ell-1}X_i\Bigr)=\Gamma_\ell .
$$

Moreover, $\Gamma(h)=0$ for $|h|>M$, and for all entries $r,s$

$$
\bigl|(\Gamma_\ell-\Gamma)_{rs}\bigr|\le\frac1\ell\sum_{|h|\le M}|h|\,|\Gamma(h)_{rs}| .
$$

In particular $\Gamma_\ell\to\Gamma$ as $\ell\to\infty$.

## Depends on

- [M-dependent sequence](m-dependent-sequence.md)
- [Covariance as an integral of centred real variables](../../../moments/variances-and-covariances/covariance-as-a-centred-product-integral/covariance-as-an-integral-of-centred-real-variab.md), for the entries of the covariance matrices

## Proof depends on

- [Covariance of a linear map](../../../moments/sensitivity-and-uncertainty-propagation-covarian/covariance-linear-map.md), for the covariance of an average as a double sum
- [Measurable functions of independent random variables are independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md), for the coordinates of independent vectors
- [Covariance and correlation of independent variables](../../../moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md), for $\Gamma(h)=0$ if $|h|>M$

## Expansion

The proof counts the pairs $(i,j)$ of indices with $j-i=h$ and treats $\ell>M$ and $\ell\le M$ separately in the bound. A source check looks for the first identity in a textbook on stationary time series.

## Sources

- P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., Springer, 1991, [doi:10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4), §7.1, for the variance of the sample mean of a stationary sequence, as background (not read; unverified).

The statement in this form and its proof are derived here.
