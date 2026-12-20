# Moment generating function of a law on [0, 1] below that of the Bernoulli law

Let $\nu$ be a [probability measure](../../foundations/probability-measures/is-probability-measure.md) on the interval
$[0, 1]$ with its Borel sets, and let $\mu = \int x \, d\nu(x)$ be its mean, a
[Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md).
Then for every real $\lambda$,

$$
\int e^{\lambda x} \, d\nu(x) \le 1 - \mu + \mu e^{\lambda},
$$

where the right side is the moment generating function at $\lambda$ of the Bernoulli law with parameter $\mu$, and
$e^{x}$ is the [exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md).

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

- [Convexity of the real exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/convex-on-exp.md)
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Integral of a constant](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)

## Sources

- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, "Kullback–Leibler upper confidence bounds for optimal sequential allocation", *The Annals of Statistics* 41(3) (2013), 1516–1541; the version read is arXiv:1210.1136v4, the journal's text with its own pagination, whose pages are used here, <https://arxiv.org/abs/1210.1136v4>: Section 6.1, the first inequality of Lemma 1 (p. 17), stated for a probability distribution on $[0, 1]$ with expectation $\mu$ and attributed by the source to Hoeffding (1963) (not read; unverified).
