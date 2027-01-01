# Fixed-block lower bound for the spherical free energy

Let $Z_N$ be the [spherical mixed $p$-spin partition function](spherical-cavity-fields.md) for a fixed sequence $\beta_p\ge 0$ with $\sum_{p\ge 1}2^p\beta_p^2<\infty$. The expectation $\mathbb E$ is over the Gaussian couplings.

**Chen, §2, (2.8).** For each fixed positive integer $M$,

$$
\liminf_{N\to\infty}\frac{1}{N}\mathbb E\log Z_N
\ \ge\ \frac{1}{M}\liminf_{N\to\infty}\mathbb E\log\frac{Z_{N+M}}{Z_N}.
$$

## Depends on

- [Gibbs measure and cavity fields for the spherical mixed p-spin model](spherical-cavity-fields.md): $Z_N$ and $Z_{N+M}$.

## Proof depends on

- [Integrability of a quenched log partition function](integrability-of-a-quenched-log-partition-function.md), for the two finite means in the expected log ratio.
- [Finite sums of independent centred Gaussian variables](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/has-law-partial-sum.md), for the law of each finite truncation of the Hamiltonian.
- [Integrability of a log-linear risk under a normal law](../../../Probability/linear-models-multivariate/logistic-negative-log-likelihood-convexity-gradi/measurement-error-in-logistic-regression/integrable-exp-affine-gaussian-real.md), for the exponential of a Gaussian term.
- [Gaussian exponential integral](../../../Probability/linear-models-multivariate/logistic-negative-log-likelihood-convexity-gradi/measurement-error-in-logistic-regression/integral-exp-affine-gaussian-real.md), for each finite truncation of the Hamiltonian.
- [Integrating a countable sum of nonnegative functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md), for the sum of absolute values of the contributions of each order.
- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md), for the increasing tail infima of the exponentials of the truncations.

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §2, (2.8).
