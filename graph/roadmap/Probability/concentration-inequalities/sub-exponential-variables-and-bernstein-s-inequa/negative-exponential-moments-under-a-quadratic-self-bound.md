# Negative exponential moments under a quadratic self-bound

Let $n\ge 1$ be an integer and $X=(X_1,\ldots,X_n)$ a vector of independent
$[0,1]$-valued random variables on a probability space. Let $f:[0,1]^n\to[0,\infty)$
and $f_i:[0,1]^n\to\mathbb R$ for $1\le i\le n$ be bounded Borel functions.
Each $f_i$ is unchanged when only coordinate $i$ varies. For every $x\in[0,1]^n$
suppose the differences $D_i(x)=f(x)-f_i(x)$ satisfy

$$
0\le D_i(x)\le 1\quad(1\le i\le n),\qquad
\sum_{i=1}^n D_i(x)^2\le f(x).
$$

Then for $Y=f(X)$ and every $\lambda\ge 0$,

$$
\mathbb E[e^{-\lambda Y}]\le
\exp\bigl((e^{-\lambda}-1)\mathbb E[Y]\bigr).
$$

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Joint law of a finite independent family of random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Linear lower bound for the exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Expansion

It remains to check the entropy inequality for arbitrary coordinate laws on $[0,1]$,
the bound using the squared differences, and the integration of the resulting
differential inequality at $\lambda=0$. Identical laws and finite supports are
not assumed.

## Sources

This result is derived here. The citation below identifies the empirical Bernstein bound and its conventions.

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", arXiv:2307.13586v4, the version read: Appendix A, Lemma 19 (p. 23), stated there after Theorem 4 of A. Maurer and M. Pontil, "Empirical Bernstein bounds and sample variance penalization", COLT 2009. [arXiv](https://arxiv.org/abs/2307.13586v4)
