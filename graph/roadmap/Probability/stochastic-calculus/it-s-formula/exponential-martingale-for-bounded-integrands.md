# Exponential martingale for bounded integrands

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space and $B$ a real $(\mathcal F_t)$-Brownian motion: adapted, with continuous paths, $B_0=0$, and each increment $B_t-B_s$ ($s\le t$) independent of $\mathcal F_s$ with law $\mathcal N(0,t-s)$. Let $\theta$ be a progressively measurable process with $|\theta_s|\le C$ for all $s$ and $\omega$, and fix a horizon $T>0$. Put

$$Z_t=\exp\Bigl(\int_0^t\theta_s\,dB_s-\frac12\int_0^t\theta_s^2\,ds\Bigr),\qquad 0\le t\le T .$$

Then:

1. $Z_t=1+\int_0^tZ_s\theta_s\,dB_s$ for all $t\le T$, almost surely;
2. $Z$ is a true martingale on $[0,T]$, and $\mathbb EZ_T=1$;
3. $\mathbb EZ_T^2\le e^{C^2T}$.

If $\theta$ is deterministic, $\int_0^T\theta\,dB\sim\mathcal N(0,v)$ with $v=\int_0^T\theta_s^2\,ds$, so $Z_T$ is lognormal with mean $1$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Multidimensional Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Localized Itô integral and integrals up to stopping times](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Gaussian (normal) distribution on the real line](../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Log-normal distribution](../../distributions/continuous/gaussian-and-log-normal-laws/log-normal-distribution/log-normal-measure.md)

## Proof depends on

- [Itô's formula for Itô processes with locally integrable coefficients](ito-formula-for-ito-processes-time-dependent-loc.md)
- [Stochastic exponentials of bounded Brownian integrands are martingales](martingale-exponentials-of-bounded-brownian-integrands.md)
- [Martingales and martingale problems are preserved by the usual augmentation](../../martingales/stopping-times-and-martingale-problems/martingales-and-martingale-problems-are-preserve.md)
- [Homogeneity of the Itô integral](../it-integral/ito-integral-smul.md)
- [Wiener integrals of deterministic integrands are Gaussian](../it-integral/wiener-integrals-of-deterministic-integrands-are-gaussian.md)
- [Adding a constant to a real Gaussian random variable](../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-real-add-const.md)
- [Law of a composition](../../foundations/laws-of-random-variables-and-identical-distribut/has-law-comp.md)
- [Mean of the log-normal distribution](../../distributions/continuous/gaussian-and-log-normal-laws/log-normal-distribution/integral-id-log-normal-measure.md)

## Expansion

No source read states this lemma as it stands. A full expansion still needs the following.

- Item 1 from a settled source for progressive bounded $\theta$. Lead: J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Springer (2016), Proposition 5.11.
- Item 2 for a filtration that need not satisfy the usual conditions, which the page on [stochastic exponentials of bounded Brownian integrands](martingale-exponentials-of-bounded-brownian-integrands.md) assumes: the passage from $(\mathcal F_t)$ to its usual augmentation and back.
- Item 3 from a settled source: no source read states the bound $\mathbb EZ_T^2\le e^{C^2T}$. Leads: I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer (1991), Section 3.5; Le Gall (2016), Chapter 5.
- A settled source or a Lean proof of the deterministic clause, including the case $v=0$.

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), <https://link.springer.com/book/10.1007/978-3-662-06400-9>, exponential martingales (statement and proof).
- A. Eberle, *Introduction to Stochastic Analysis*, lecture notes, University of Bonn, version of July 14, 2025, [PDF](https://uni-bonn.sciebo.de/s/kzTUFff5FrWGAay/download?path=%2F&files=IntroStochAnalysis2025.pdf), Section 7.3, pp. 133–136: Theorem 7.13 (Novikov), p. 135, and Example (Bounded drifts), p. 136.
