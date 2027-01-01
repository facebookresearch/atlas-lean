# Exact Student pivot for Stein's two-stage interval

Let $X_1,X_2,\ldots$ be independent $\mathcal N(\mu,\sigma^2)$ observations with unknown $\mu\in\mathbb R$ and $\sigma>0$. Write $\bar X_n=n^{-1}\sum_{i=1}^n X_i$ for $n\ge 1$. For an integer $m\ge 2$, let $s_m$ be the nonnegative pilot standard deviation, with

$$
s_m^2=\frac{1}{m-1}\sum_{i=1}^m(X_i-\bar X_m)^2.
$$

Fix $d>0$ and $0<\alpha<1$. Let $t$ be the $1-\alpha/2$ quantile of Student's $t$ law with $m-1$ degrees of freedom. Set

$$
N=\max\left\{m,\left\lfloor\frac{t^2s_m^2}{d^2}\right\rfloor+1\right\}.
$$

The claim attributed to Stein (1945, Section 2) (not read; unverified) is that the statistic

$$
T=\frac{\sqrt N(\bar X_N-\mu)}{s_m}
$$

has exactly Student's $t$ law with $m-1$ degrees of freedom. The law is unconditional, and $\bar X_N$ includes all $m$ pilot observations. Take $T=0$ when $s_m=0$.

## Expansion

The proof obligations include the conditional law of $\bar X_N$ given $s_m^2$ alone, independence of the standardized mean from $s_m^2$, and the chi-square law of the scaled pilot variance. The case $N=m$ is included.

## Depends on

- [Independent random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Gaussian distribution on the real line](../../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Sample mean of the first terms of a sequence](../../../statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/sample-mean.md)
- [Variance with divisor $m-1$](../../../nonparametric-survival/potential-outcomes-and-causal-identification/pop-var.md)
- [Sample standard deviation](../../../../Chemistry/analytical-chemistry/statistical-treatment-of-analytical-data/sample-std-dev.md)
- [Student's $t$ law](../../../linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/student-tmeasure.md)
- [Quantile function of a real measure](../../../distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

## Proof depends on

- [Independence of the Gaussian sample mean and sum of squared deviations](../../../linear-models-multivariate/cochran-s-theorem/indep-fun-sample-mean-sum-sq-dev.md)
- [Independence of disjoint blocks of independent σ-algebras](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)
- [Joint law of a finite independent family](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Law of the Gaussian sample mean](../../../linear-models-multivariate/cochran-s-theorem/has-law-sample-mean.md)
- [Standardizing an i.i.d. normal vector](../../../linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/has-law-pi-gaussian-real-standardize.md)
- [Regular conditional distribution](../../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Identification of a conditional distribution on rectangles](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/cond-distrib-ae-eq-of-rectangles.md)
- [A constant conditional law gives independence](../../../linear-models-multivariate/ordinary-least-squares/random-design-linear-models-conditionally-on-the/indep-fun-has-law-of-cond-distrib-ae-eq.md)
- [Chi-square law of the within-group sum of squares](../../../linear-models-multivariate/cochran-s-theorem/analysis-of-variance/has-law-sum-sq-within-div.md)
- [A chi-square law has no atoms](../../../distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure-singleton.md)
- [Measurable functions of independent random variables are independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Student's $t$ law as a ratio](../../../linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/map-div-sqrt-chi-square-eq-student-t.md)

## Sources

- C. Stein, “A two-sample test for a linear hypothesis whose power is independent of the variance”, *The Annals of Mathematical Statistics* (1945), [Section 2](https://doi.org/10.1214/aoms/1177731088) (not read; unverified).
