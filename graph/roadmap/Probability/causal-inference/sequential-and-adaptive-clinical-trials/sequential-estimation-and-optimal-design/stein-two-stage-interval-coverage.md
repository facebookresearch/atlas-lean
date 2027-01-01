# Coverage of Stein's two-stage fixed-width interval

Let $X_1,X_2,\ldots$ be independent $\mathcal N(\mu,\sigma^2)$ observations with unknown $\mu\in\mathbb R$ and $\sigma>0$. Fix an integer $m\ge 2$, a half-width $d>0$ and $0<\alpha<1$. Write $\bar X_n$ for the mean of the first $n$ observations and $s_m$ for the sample standard deviation of the first $m$, with variance divisor $m-1$.

Let $t$ be the $1-\alpha/2$ quantile of Student's $t$ law with $m-1$ degrees of freedom. Stein's rule chooses the total sample size

$$
N=\max\left\{m,\left\lfloor\frac{t^2s_m^2}{d^2}\right\rfloor+1\right\}.
$$

The interval $[\bar X_N-d,\bar X_N+d]$ uses all $N$ observations, including the pilot. The coverage claim attributed to Stein (1945, Section 2) (not read; unverified) is that for every $\mu\in\mathbb R$ and $\sigma>0$,

$$
\mathbb P_{\mu,\sigma^2}\bigl(|\bar X_N-\mu|\le d\bigr)\ge 1-\alpha.
$$

## Expansion

The width comparison to check on the [Student pivot](student-pivot-at-pilot-variance-sample-size.md) scale is $\sqrt N\,d/s_m\ge t$ on $s_m>0$, including when $N=m$ or $t^2s_m^2/d^2$ is an integer.

## Depends on

- [Exact Student pivot for Stein's two-stage interval](student-pivot-at-pilot-variance-sample-size.md)
- [Quantile function of a real measure](../../../distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

## Proof depends on

- [Almost sure positivity of the sample standard deviation](../../../distributions/continuous/continuous-distributions-sampling-identities-and/ae-sample-std-dev-pos.md)
- [One-sample $t$ statistic](../../../linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/map-t-statistic-pi-gaussian-real.md)
- [Exact coverage of the one-sample $t$ interval](../../../linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/normal-theory/one-sample-t-interval-coverage-eq.md)

## Sources

- C. Stein, “A two-sample test for a linear hypothesis whose power is independent of the variance”, *The Annals of Mathematical Statistics* (1945), [Section 2](https://doi.org/10.1214/aoms/1177731088) (not read; unverified).
