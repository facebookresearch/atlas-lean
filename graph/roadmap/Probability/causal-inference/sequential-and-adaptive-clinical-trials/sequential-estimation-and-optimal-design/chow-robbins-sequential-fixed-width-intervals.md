# Chow–Robbins sequential fixed-width confidence intervals

For any distribution with finite variance, a purely sequential rule that stops once the sample size exceeds the estimated optimal size gives fixed-width intervals that are asymptotically exact in coverage, and under slightly more than two moments also asymptotically efficient in expected sample size.

**Theorem (Chow–Robbins).** Let $X_1, X_2, \dots$ be i.i.d. with unknown mean $\mu$ and unknown variance $0 < \sigma^2 < \infty$, fix $0 < \alpha < 1$, let $(a_n)$ be positive constants with $a_n \to z = \Phi^{-1}(1 - \alpha/2)$, let $s_n^2$ be the sample variance and, for half-width $d > 0$ and a fixed $n_0 \ge 2$,

$$
N_d = \inf\Bigl\{ n \ge n_0 : n \ge \frac{a_n^2}{d^2}\Bigl(s_n^2 + \frac{1}{n}\Bigr) \Bigr\}.
$$

Then $N_d < \infty$ almost surely, and as $d \to 0$, with $n_d^\ast = z^2\sigma^2/d^2$,

$$
\frac{N_d}{n_d^\ast} \to 1 \ \text{a.s.}, \qquad \mathbb{P}\bigl(|\bar X_{N_d} - \mu| \le d\bigr) \to 1 - \alpha .
$$

If moreover $\mathbb{E}|X_1|^{2+\varepsilon} < \infty$ for some $\varepsilon > 0$, then $\mathbb{E}N_d / n_d^\ast \to 1$.

## Expansion

For coverage, link Rényi's random-sum form of Anscombe's theorem for the centered observations at index $N_d$ and scale $n_d^\ast$. Specify the change from $\sqrt{N_d}(\bar X_{N_d}-\mu)/\sigma$ to $\sqrt{n_d^\ast}(\bar X_{N_d}-\mu)/\sigma$ and the passage to the interval probability.

## Depends on

- [Exact coverage of the one-sample t interval](../../../linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/normal-theory/one-sample-t-interval-coverage-eq.md)
- [Stein's two-stage fixed-width confidence interval](stein-two-stage-fixed-width-confidence-interval.md)

## Proof depends on

- [Exact coverage of the one-sample t interval](../../../linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/normal-theory/one-sample-t-interval-coverage-eq.md)
- [Stein's two-stage fixed-width confidence interval](stein-two-stage-fixed-width-confidence-interval.md)
- [Lln ae and L1](../../../laws-of-large-numbers/classical-inequalities-and-limit-theorems/lln-ae-and-l1.md)
- [Backwards martingale convergence theorem, almost sure convergence](../../../martingales/backwards-martingales-and-l-vy-s-downward-theore/backwards-martingale-ae-tendsto.md)
- [Sample variance as a U-statistic](sample-variance-as-u-statistic.md)
- [Unbiasedness of the sample variance of an i.i.d. sample](../../../statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/integral-sample-variance-of-iid-fin.md)
- [Order-two U-statistics form a reverse martingale](reverse-martingale-of-order-two-u-statistics.md)
- [Sequential sample size from a nonnegative U-statistic](sample-size-from-a-nonnegative-u-statistic.md)
- [Positivity of the upper standard normal quantiles](../../../distributions/continuous/gaussian-and-log-normal-laws/continuity-of-the-gaussian-cdf/cdf-quantile-gaussian-real-pos.md)
- [Slutsky's theorem (ratio form)](../../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/div-of-tendsto-in-measure-const.md)
- [Asymptotic coverage of studentized confidence intervals](../../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/asymptotic-coverage-of-studentized-intervals.md)

## Sources

- Y. S. Chow and H. Robbins, "On the asymptotic theory of fixed-width sequential confidence intervals for the mean", *The Annals of Mathematical Statistics*, 1965, Theorem 1, <https://doi.org/10.1214/aoms/1177700156>.
- Allan Gut, [*Anscombe's theorem 60 years later*](https://uu.diva-portal.org/smash/get/diva2:438123/FULLTEXT01.pdf#page=5), Uppsala University, U.U.D.M. Report 2011:14, §2, Theorem 2.3 and Remark 2.5, p. 3, for the random-sum central limit theorem and the choice of scale.
- ATLAS, `ProbabilityTheory.renyi_random_sum_clt` in `MathlibExt.Probability.Anscombe`, for the random-sum limits with both normalizations along a countably generated filter.
