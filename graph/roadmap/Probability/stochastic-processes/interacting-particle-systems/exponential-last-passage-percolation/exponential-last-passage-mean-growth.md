# Mean growth of exponential last-passage time

Fix a real aspect parameter $\gamma\ge1$. In the [rate-one exponential last-passage model](rate-one-exponential-last-passage-time.md), let $N$ run through the positive integers and set $M=\lfloor\gamma N\rfloor$, with the floor giving the largest integer at most $\gamma N$. Then

$$
\lim_{N\to\infty}\frac{1}{N}\,\mathbb E[H(\lfloor\gamma N\rfloor,N)]=(1+\sqrt\gamma)^2.
$$

This is the asymptotic mean of the uncentered time, not convergence of any moment of its centered fluctuations.

## Depends on

- [Rate-one exponential last-passage time](rate-one-exponential-last-passage-time.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

- [Finite exponential last-passage law and the Laguerre ensemble](exponential-last-passage-laguerre-law.md)
- [Layer-cake formula for powers](../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md): the nonnegative first moment, with power one.

## Expansion

State the right edge of the continuous Laguerre log-gas equilibrium measure and the control of extreme-eigenvalue tails needed for the mean limit. Keep the continuous potential and its domain at zero distinct from those of the discrete geometric model.

## Sources

- K. Johansson, *Shape Fluctuations and Random Matrices*, Commun. Math. Phys. 209 (2000), 437–476, [DOI](https://doi.org/10.1007/s002200050027), §1, Theorem 1.6, Eq. (1.19), p. 442. Section 2.2, Remark 2.3, p. 450, identifies the continuous Coulomb-gas specialization used for (1.19)–(1.21). Remark 2.5, p. 452, distinguishes the mean limit from the unproved moment convergence of the rescaled variables in that treatment.
