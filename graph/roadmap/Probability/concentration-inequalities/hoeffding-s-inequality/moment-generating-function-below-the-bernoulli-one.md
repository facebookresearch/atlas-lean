# Moment generating function of a variable in [0, 1] below that of the Bernoulli law

Let $X$ be a real random variable with values in $[0, 1]$ almost surely, and let $\mu = \mathbb{E}[X]$ be its
[expected value](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md).
Then for every real $\lambda$,

$$
\mathbb{E}\big[e^{\lambda X}\big] \le 1 - \mu + \mu e^{\lambda},
$$

where the right side is the moment generating function at $\lambda$ of the Bernoulli law with parameter $\mu$, and
$e^{x}$ is the [exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/real-exponential-power-series.md).

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/real-exponential-power-series.md)

## Proof depends on

None.

## Sources

- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, "Kullback–Leibler upper confidence bounds for optimal sequential allocation", *The Annals of Statistics* 41(3) (2013), 1516–1541; the version read is arXiv:1210.1136v4, the journal's text with its own pagination, whose pages are used here, <https://arxiv.org/abs/1210.1136v4>: Section 6.1, the first inequality of Lemma 1 (p. 17), stated for a probability distribution on $[0, 1]$ with expectation $\mu$ and attributed by the source to Hoeffding (1963).
