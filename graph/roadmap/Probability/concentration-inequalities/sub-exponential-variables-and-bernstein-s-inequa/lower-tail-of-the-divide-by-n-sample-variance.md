# Lower tail of the divide-by-$n$ sample variance

Let $n\ge 2$ be an integer. On a probability space let $X_1,\ldots,X_n$ be independent
random variables with values in $[0,1]$, possibly with different laws. Set

$$
\bar X=\frac1n\sum_{i=1}^n X_i,\qquad
\hat V_n=\frac1n\sum_{i=1}^n(X_i-\bar X)^2,\qquad
m=\mathbb E[\hat V_n].
$$

For every real $u > 0$,

$$
\mathbb P\!\left[m-\hat V_n > \sqrt{\frac{2mu}{n}}\right]\le e^{-u}.
$$

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Divide-by-n sample variance](../../moments/finite-probability-moments-least-squares-and-mod/sample-var.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [A quadratic self-bound for the sample variance](quadratic-self-bound-for-the-sample-variance.md)
- [Negative exponential moments under a quadratic self-bound](negative-exponential-moments-under-a-quadratic-self-bound.md)
- [Linear lower bound for the exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Markov's inequality](../../stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Expansion

It remains to check the exponential bound for $n\hat V_n$ and the choice of
the exponential parameter when $m > 0$. Check the strict tail event separately
when $m=0$.

## Sources

This result is derived here. The citation below identifies the empirical Bernstein bound and its conventions.

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", arXiv:2307.13586v4, the version read: Appendix A, Lemma 19 (p. 23), stated there after Theorem 4 of A. Maurer and M. Pontil, "Empirical Bernstein bounds and sample variance penalization", COLT 2009. [arXiv](https://arxiv.org/abs/2307.13586v4)
