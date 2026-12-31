# Localization of a fixed mean shift with untrimmed candidate cuts

Let $(\varepsilon_t)_{t\in\mathbb Z}$ be independent, identically distributed real random variables with an atomless law, mean zero and finite variance. For real coefficients satisfying

$$
\sum_{j\ge 0} j|a_j|<\infty,\qquad \sum_{j\ge 0}a_j\ne 0,\qquad a_0\ne 0,
$$

let $X_t=\sum_{j\ge 0}a_j\varepsilon_{t-j}$ for $t\in\mathbb Z$.

Fix $0<\tau_0<1$ and real means $\mu_1,\mu_2$ with fixed jump $\delta=\mu_2-\mu_1\ne 0$. For $n\ge 2$, put $k_0=\lfloor n\tau_0\rfloor$ and observe

$$
Y_t=\begin{cases}
\mu_1+X_t,&1\le t\le k_0,\\
\mu_2+X_t,&k_0<t\le n.
\end{cases}
$$

Write $\bar Y_{a:b}$ for the sample mean of $Y_a,\ldots,Y_b$. Let $\hat k$ be the smallest minimizer over all integers $1\le k<n$ of the residual sum of squares for two unrestricted means,

$$
S(k)=\sum_{t=1}^k(Y_t-\bar Y_{1:k})^2+\sum_{t=k+1}^n(Y_t-\bar Y_{k+1:n})^2.
$$

Then $\hat k-k_0=O_P(1)$ as $n\to\infty$, with both $k=1$ and $k=n-1$ admissible. That is,

$$
\lim_{M\to\infty}\limsup_{n\to\infty}\Pr(|\hat k-k_0|>M)=0.
$$

## Depends on

- [Sample mean over a set of units](../../../nonparametric-survival/potential-outcomes-and-causal-identification/sample-mean.md)
- [Independent random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Atomless measure](../../../../MeasureTheory/measures/atomless-measures/is-atomless.md)
- [Tightness on the real line](../../../convergence-of-measures/tightness-of-probability-measures/is-tight-family-real.md)

## Proof depends on

- [The sample mean minimizes the sum of squared deviations](../../bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/sum-sq-sub-sample-mean-le.md)
- [Residual sum of squares for two disjoint intervals](residual-sum-of-squares-for-two-disjoint-intervals.md)
- [Variance of a sum of uncorrelated variables with equal variance](../../../moments/variances-and-covariances/variance-sum-eq-card-mul-of-uncorrelated.md)
- [Doob's L² maximal inequality, finite horizon](../../../martingales/doob-s-maximal-inequalities/doob-sq-maximal-ineq.md): for the shifted innovation sums.
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)
- [Markov's inequality](../../../stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Sources

The localization bound is derived here. The references give context for least squares estimation of a change point.

- [J. Bai, *Least squares estimation of a shift in linear processes*, Journal of Time Series Analysis (1994)][bai1994shift], Propositions 1 and 2 (not read; unverified).
- [D. V. Hinkley, *Inference about the change-point in a sequence of random variables*, Biometrika (1970)][hinkley1970changepoint], Section 3 (not read; unverified).

[bai1994shift]: https://doi.org/10.1111/j.1467-9892.1994.tb00204.x
[hinkley1970changepoint]: https://doi.org/10.1093/biomet/57.1.1
