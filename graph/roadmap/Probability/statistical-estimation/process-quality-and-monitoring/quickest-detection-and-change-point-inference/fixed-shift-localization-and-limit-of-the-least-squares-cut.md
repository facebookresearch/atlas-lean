# Fixed-shift localization and the limit law of the least squares change point

The following claim is attributed to Hinkley and Bai. It concerns one fixed change in mean and a fit by two unrestricted sample means.

Let $Y_t = \mu_1 + X_t$ for $t \le k_0$ and $Y_t = \mu_2 + X_t$ for $t > k_0$, $t = 1, \dots, n$, where $k_0 = \lfloor \tau_0 n \rfloor$ with $\tau_0 \in (0,1)$, $\delta = \mu_2 - \mu_1 \ne 0$ is fixed, and $X_t = \sum_{j \ge 0} a_j \varepsilon_{t-j}$ with $\sum_j j|a_j| < \infty$, $\sum_j a_j \ne 0$, $a_0 \ne 0$, and i.i.d. $\varepsilon_t$ with mean zero, finite variance and an atomless law. Let $\hat k$ be the smallest minimizer over $1 \le k < n$ of the residual sum of squares $S(k)$ of fitting separate means to $Y_1, \dots, Y_k$ and $Y_{k+1}, \dots, Y_n$. Then $\hat k - k_0 = O_P(1)$, hence $\hat k/n = \tau_0 + O_P(n^{-1})$, and

$$
\hat k - k_0 \rightsquigarrow \operatorname*{argmax}_{j \in \mathbb{Z}} W(j), \qquad W(j) = \begin{cases} -\tfrac12 j\delta^2 - \delta\sum_{t=1}^{j} \xi_t, & j > 0, \\ 0, & j = 0, \\ -\tfrac12 |j|\delta^2 + \delta\sum_{t=j+1}^{0} \xi_t, & j < 0, \end{cases}
$$

where the sequences $(\xi_t)_{t\ge 1}$ and $(\xi_t)_{t\le 0}$ have the respective marginal laws of $(X_t)_{t\ge 1}$ and $(X_t)_{t\le 0}$. The claim is that for the limiting joint law the maximizer of $W$ exists and is almost surely unique. Identifying that joint law remains an expansion goal.

## Depends on

- [Sample mean over a set of units](../../../nonparametric-survival/potential-outcomes-and-causal-identification/sample-mean.md): each fit uses the observations on its own side of the candidate cut.
- [Independent random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md): independence applies to the innovations.
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md): the innovations have a common law.
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md): the innovations are centered and have finite second moment.
- [Atomless measure](../../../../MeasureTheory/measures/atomless-measures/is-atomless.md): the assumption on the innovation law.
- [Convergence in distribution through bounded continuous functions](../../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md): convergence in law of the integer error viewed as a real random variable.

## Proof depends on

- [The sample mean minimizes the sum of squared deviations](../../bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/sum-sq-sub-sample-mean-le.md): fit a separate constant on each segment.
- [Residual sum of squares for two disjoint intervals](residual-sum-of-squares-for-two-disjoint-intervals.md): compare two cuts by pooling different adjacent pairs of the three blocks they determine.
- [Atomless measures have null singletons](../../../../MeasureTheory/measures/atomless-measures/null-singleton-class.md): exclude a prescribed value of the most recent innovation when testing for a tie.

## Expansion

- Establish the stationary linear process representation and consistency of the outer segment means. For a fixed displacement $j$, control the remainder from replacing those means by the true levels in the two pooling corrections.
- Prove a Hájek–Rényi type maximal bound for the dependent partial sums. Use it to localize the minimizer uniformly over candidate cuts, including those near the sample ends. Deduce the rate for the estimated fraction, accounting for the floor in $k_0$.
- On each finite window of integer displacements, prove joint convergence of the centered criterion $-\tfrac12(S(k_0+j)-S(k_0))$ to $W(j)$. Determine whether the two halves arise from one stationary copy of $(X_t)_{t\in\mathbb Z}$ and under what conditions the halves are independent. Verify the joint law under the stated hypotheses against a checked source.
- Prove that the drift dominates at both ends by a law of large numbers. Establish uniqueness by conditioning on the past before the most recent innovation with a nonzero coefficient in each pairwise difference. Justify passage from the finite-window maximizer to the maximizer over all integers.

## Sources

- [J. Bai, *Least squares estimation of a shift in linear processes*, Journal of Time Series Analysis (1994)][bai1994shift], Propositions 1 and 2 (not read; unverified).
- [D. V. Hinkley, *Inference about the change-point in a sequence of random variables*, Biometrika (1970)][hinkley1970changepoint], Section 3 (not read; unverified).

[bai1994shift]: https://doi.org/10.1111/j.1467-9892.1994.tb00204.x
[hinkley1970changepoint]: https://doi.org/10.1093/biomet/57.1.1
