# The joint two-sided argmax law of the fitted mean-change index

Let $X_t=\sum_{j\ge 0}a_j\varepsilon_{t-j}$ for $t\in\mathbb Z$, where the real innovations $(\varepsilon_t)_{t\in\mathbb Z}$ are independent and identically distributed with an atomless law, mean zero and finite variance. Assume the real coefficients satisfy

$$
\sum_{j\ge 0}j|a_j|<\infty,\qquad \sum_{j\ge 0}a_j\ne 0,\qquad a_0\ne 0.
$$

Fix $0<\tau_0<1$ and real means $\mu_1,\mu_2$ with fixed jump $\delta=\mu_2-\mu_1\ne 0$. For $n\ge 2$, let $k_0=\lfloor n\tau_0\rfloor$. Observe $Y_t=\mu_1+X_t$ for $1\le t\le k_0$ and $Y_t=\mu_2+X_t$ for $k_0<t\le n$. Let $\hat k$ be the smallest minimizer over all integers $1\le k<n$ of the residual sum of squares obtained by fitting a separate unrestricted sample mean on each side of the cut after $k$.

Take a single process $(\xi_t)_{t\in\mathbb Z}$ with the joint law of the stationary process $(X_t)_{t\in\mathbb Z}$. Use this same copy on both sides of zero, without imposing independence between the halves. Define

$$
W(j)=\begin{cases}
-\tfrac12 j\delta^2-\delta\sum_{t=1}^j\xi_t,&j>0,\\
0,&j=0,\\
-\tfrac12 |j|\delta^2+\delta\sum_{t=j+1}^0\xi_t,&j<0.
\end{cases}
$$

Almost surely $W$ has a unique maximizer on $\mathbb Z$. As $n\to\infty$,

$$
\hat k-k_0\ \rightsquigarrow\ \operatorname*{argmax}_{j\in\mathbb Z}W(j),
\qquad \frac{\hat k}{n}=\tau_0+O_P(n^{-1}).
$$

Here $\rightsquigarrow$ denotes convergence in distribution, and the rate means that $n(\hat k/n-\tau_0)$ is bounded in probability.

## Depends on

- [Sample mean over a set of units](../../../nonparametric-survival/potential-outcomes-and-causal-identification/sample-mean.md)
- [Independent random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Atomless measure](../../../../MeasureTheory/measures/atomless-measures/is-atomless.md)
- [Convergence in distribution through bounded continuous functions](../../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)
- [Tightness on the real line](../../../convergence-of-measures/tightness-of-probability-measures/is-tight-family-real.md)

## Proof depends on

- [Localization of a fixed mean shift with untrimmed candidate cuts](localization-of-a-fixed-mean-shift-with-untrimmed-candidate-cuts.md)
- [Residual sum of squares for two disjoint intervals](residual-sum-of-squares-for-two-disjoint-intervals.md)
- [Doob's L² maximal inequality, finite horizon](../../../martingales/doob-s-maximal-inequalities/doob-sq-maximal-ineq.md)
- [First Borel–Cantelli lemma](../../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Independent tuples on disjoint index sets](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independent-tuples-on-disjoint-index-sets.md)
- [Atomless measures have null singletons](../../../../MeasureTheory/measures/atomless-measures/null-singleton-class.md)

## Sources

The joint law and the convergence statements are derived here. The references give context for least squares estimation of a change point.

- [J. Bai, *Least squares estimation of a shift in linear processes*, Journal of Time Series Analysis (1994)][bai1994shift], Propositions 1 and 2 (not read; unverified).
- [D. V. Hinkley, *Inference about the change-point in a sequence of random variables*, Biometrika (1970)][hinkley1970changepoint], Section 3 (not read; unverified).

[bai1994shift]: https://doi.org/10.1111/j.1467-9892.1994.tb00204.x
[hinkley1970changepoint]: https://doi.org/10.1093/biomet/57.1.1
