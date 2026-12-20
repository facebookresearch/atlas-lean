# The exact law of a sample maximum

Let $X_1,\ldots,X_n$ be mutually independent real random variables with common distribution function $F(t)=\Pr(X_1\le t)$, where $n\ge 1$. For $M_n=\max_{1\le i\le n}X_i$ and every real $t$,

$$
\Pr(M_n\le t)=F(t)^n.
$$

Consequently, for a centering constant $b_n\in\mathbb R$, a scale $a_n>0$ and every real $x$,

$$
\Pr\!\left(\frac{M_n-b_n}{a_n}\le x\right)=F(b_n+a_nx)^n.
$$

## Why the power appears

The maximum is at most $t$ exactly when **every** observation is at most $t$. Independence turns this intersection probability into a product; identical distributions make the factors equal. Neither a density nor continuity is needed. Positive scale preserves the inequality when one solves it for $M_n$.

**Check.** Toss two independent fair coins, recording tails as 0 and heads as 1. The maximum is 0 only on two tails, with probability $1/4$. If the second reading instead copies the first, both margins are still fair but the probability is $1/2$. It is the product step, not the description of the event, that breaks.

## Why move the cutoff?

For a fixed $t$ with $F(t)<1$, the probability $F(t)^n$ tends to zero. To keep seeing both outcomes, look near a cutoff $t_n$ where one observation exceeds it with probability about $1/n$. For example, under the [rate-one exponential law](../../continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-le-of-has-law-exp-measure.md), $\Pr(X_1>\log n)=1/n$. Centering subtracts this moving reference point; scaling expresses deviations from it in units of $a_n$. The [moving-cutoff criterion](maxima-tail-criterion.md) turns a tail count into a limit, and the [exponential capstone](maxima-exponential-cdf.md) finds the whole curve.

## Depends on

- [Definition of a distribution function](../../../convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md)
- [Mutual independence of random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Joint law of a finite independent family](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)

## Sources

- Richard A. Davis, [*Extreme Value Theory in Time Series Analysis*](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=2), Strasbourg (2008), slides 4–5, “Classical Extreme Value Theory” and “Extremal Types Theorem”: the IID product and the moving cutoff.
- [QRM Tutorial, *Extreme value theory*](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=4), §5.1.1, Definition 5.1: positive scale, centering and a nondegenerate limit.
