# A one-sided Bernstein bound for the sample mean with true variance

Let $n\ge 1$ be an integer and $Z_1,\ldots,Z_n$ independent, identically distributed
$[0,1]$-valued random variables on a probability space. Put $\mu=\mathbb E[Z_1]$,
$\sigma^2=\operatorname{Var}(Z_1)$ and $\bar Z=n^{-1}\sum_{i=1}^n Z_i$.
For every real $u > 0$,

$$
\mathbb P\!\left[\mu-\bar Z >
\sqrt{\frac{2\sigma^2u}{n}}+\frac{u}{3n}\right]\le e^{-u}.
$$

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Equality in distribution on possibly different measure spaces](../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Variance of a real random variable](../../moments/variances-and-covariances/variance-of-a-real-random-variable.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Bennett's one-step moment generating function bound](../adaptive-martingale-tail-bounds/bennett-one-step-mgf-bound.md)
- [Joint law of a finite independent family of random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Variance as the integral of the squared deviation](../../moments/variances-and-covariances/variance-as-the-integral-of-the-squared-deviation.md)
- [Power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Markov's inequality](../../stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Expansion

It remains to check Bennett's exponential moment bound for the centered variables
$\mu-Z_i$, the coefficient $1/3$ in the linear term after choosing the exponential
parameter, and the case of zero variance.

## Related results

- [Bernstein's inequality](bernstein-inequality.md) gives a two-sided tail estimate for bounded centered summands.

## Sources

This result is derived here. The citation below identifies the empirical Bernstein bound and its conventions.

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", arXiv:2307.13586v4, the version read: Appendix A, Lemma 19 (p. 23), stated there after Theorem 4 of A. Maurer and M. Pontil, "Empirical Bernstein bounds and sample variance penalization", COLT 2009. [arXiv](https://arxiv.org/abs/2307.13586v4)
