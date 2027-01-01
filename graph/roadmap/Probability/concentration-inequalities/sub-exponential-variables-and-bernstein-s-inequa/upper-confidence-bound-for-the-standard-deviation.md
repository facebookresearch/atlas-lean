# An upper confidence bound for the true standard deviation

Let $n\ge 2$ be an integer, $0 < \delta\le 1$, and $Z_1,\ldots,Z_n$ independent,
identically distributed $[0,1]$-valued random variables on a probability space.
Write $\sigma=\sqrt{\operatorname{Var}(Z_1)}$, $\bar Z=n^{-1}\sum_{i=1}^n Z_i$ and
$\hat V_n=n^{-1}\sum_{i=1}^n(Z_i-\bar Z)^2$. With probability at least $1-\delta/2$,

$$
\sigma\le \sqrt{\frac{n\hat V_n}{n-1}}+
\sqrt{\frac{2\log(2/\delta)}{n-1}},
$$

where $\log$ denotes the natural logarithm.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Equality in distribution on possibly different measure spaces](../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Variance of a real random variable](../../moments/variances-and-covariances/variance-of-a-real-random-variable.md)
- [Divide-by-n sample variance](../../moments/finite-probability-moments-least-squares-and-mod/sample-var.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Lower tail of the divide-by-$n$ sample variance](lower-tail-of-the-divide-by-n-sample-variance.md)
- [Unbiasedness of the sample variance of an i.i.d. sample](../../statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/integral-sample-variance-of-iid-fin.md)

## Expansion

It remains to check the conversion from the divide-by-$n$ variance to the
unbiased variance and the passage from a lower tail for the variance to an upper
bound on the true standard deviation, including $\sigma=0$.

## Sources

This result is derived here. The citation below identifies the empirical Bernstein bound and its conventions.

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", arXiv:2307.13586v4, the version read: Appendix A, Lemma 19 (p. 23), stated there after Theorem 4 of A. Maurer and M. Pontil, "Empirical Bernstein bounds and sample variance penalization", COLT 2009. [arXiv](https://arxiv.org/abs/2307.13586v4)
