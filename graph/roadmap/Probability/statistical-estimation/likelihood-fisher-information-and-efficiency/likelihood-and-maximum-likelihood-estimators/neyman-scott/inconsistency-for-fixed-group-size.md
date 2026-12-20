# Neyman–Scott inconsistency at fixed group size

Let $T\ge 2$ be fixed. In group $i$, observe $Y_{it}=\alpha_i+U_{it}$ for $1\le t\le T$, with arbitrary real means $\alpha_i$ and independent $N(0,\sigma^2)$ errors across groups and observations, $\sigma^2>0$. Write $\bar Y_i$ for the group average and $Q_i=\sum_{t=1}^T(Y_{it}-\bar Y_i)^2$.

The joint maximum-likelihood variance formula for $n\ge 1$ groups and its expectation are

$$
\widehat\sigma_n^2=\frac{1}{nT}\sum_{i=1}^n Q_i,\qquad
\mathbb E[\widehat\sigma_n^2]=\frac{T-1}{T}\sigma^2.
$$

Moreover $\sum_{i=1}^n Q_i/\sigma^2\sim\chi^2_{n(T-1)}$, and $\widehat\sigma_n^2\to\frac{T-1}{T}\sigma^2$ almost surely as $n\to\infty$ with $T$ fixed, whatever the means $\alpha_i$; so $\widehat\sigma_n^2$ is inconsistent for $\sigma^2$. The likelihood of the within-group deviations, equivalently the likelihood conditional on the group averages $\bar Y_i$, gives the estimate $\frac{1}{n(T-1)}\sum_{i=1}^n Q_i$, which is consistent for $\sigma^2$. The formula denotes the statistic also when all $Q_i$ vanish, not a claim of a positive maximizing variance on that sample.

## Depends on

- [Gaussian groups with incidental means](gaussian-group-model.md)

## Proof depends on

- [Profile likelihood for a Gaussian group mean](profile-likelihood-for-one-group.md)
- [Residual law and moments for one Neyman–Scott group](law-of-the-within-group-sum-of-squares.md)
- [Strong law of large numbers from the ergodic theorem](../../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)

## Related results

- [Integrating out a Gaussian group mean](integrating-out-a-group-mean.md)
- [Independence of the Gaussian sample mean and residuals](../../../../linear-models-multivariate/cochran-s-theorem/indep-fun-sample-mean-residual.md)
- [The joint maximum-likelihood estimate](log-lik-max.md)
- [No maximum when all pairs agree](log-lik-unbounded.md)
- [Inconsistency of the maximum-likelihood variance](mle-variance-inconsistent.md)
- [Consistency of the conditional estimate](conditional-variance-consistent.md)

## Expansion

- Separate maximization for positive total residual sum of squares from the case where all observations agree within each group.
- Establish the pooled law $\sum_{i=1}^n Q_i/\sigma^2\sim\chi^2_{n(T-1)}$ and the almost-sure limit $\widehat\sigma_n^2\to\sigma^2(T-1)/T$ for an arbitrary sequence of means. Use the strong law on the group residual sums rather than on the observations with varying means.
- For the conditional estimate, separate conditioning on the group means $\bar Y_i$ from maximization and consistency of $\sum_{i=1}^n Q_i/[n(T-1)]$.
- Treat models with incidental variances and dynamic panel models separately from this common-variance problem.

## Sources

- M. Schumann, T. A. Severini and G. Tripathi, [*The role of score and information bias in panel data likelihoods*](https://cris.maastrichtuniversity.nl/ws/files/185174881/Schumann-2022-The-role-of-score-and.pdf#page=6), Journal of Econometrics 235(2) (2023), 1215–1238, Example 6.1, p. 1219, for fixed-size inconsistency; Appendix B.1, (B.1)–(B.5), p. 1230, for profiling and the group residual law; Remark 6.1(ii), p. 1221, and Appendix B.2, p. 1231, for the conditional likelihood discussion.
- R. Koenker, [*Incidental Parameters and Dynamic Bias in Panel Data*](http://www.econ.uiuc.edu/~roger/courses/508/lectures/L18.pdf), University of Illinois, Economics 536, Lecture 18, Fall 2016, p. 1, opening example, for the fixed-effects model, the variance estimate and its expectation.
- J. Neyman and E. L. Scott, *Consistent estimates based on partially consistent observations*, Econometrica 16 (1948), 1–32, DOI 10.2307/1914288, Example 1 (not read; unverified).
- T. Lancaster, *The incidental parameter problem since 1948*, Journal of Econometrics 95 (2000), 391–413, DOI 10.1016/S0304-4076(99)00044-5, §§2, 4, 5 and 6.1, equation (7) (not read; unverified).
