# Girsanov's theorem for bounded progressive drift

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space and $B$ a real $(\mathcal F_t)$-Brownian motion: adapted, with continuous paths, $B_0=0$, and each increment $B_t-B_s$ ($s\le t$) independent of $\mathcal F_s$ with law $\mathcal N(0,t-s)$. Let $\theta$ be progressively measurable with $|\theta_s|\le C$, fix $T>0$, let $Z$ be the [exponential martingale](exponential-martingale-for-bounded-integrands.md) $Z_t=\exp\bigl(\int_0^t\theta\,dB-\frac12\int_0^t\theta^2ds\bigr)$, and define the probability measure $\mathbb Q$ on $\mathcal F_T$ by $d\mathbb Q=Z_T\,d\mathbb P$. Then

$$W_t=B_t-\int_0^t\theta_s\,ds,\qquad0\le t\le T,$$

is an $(\mathcal F_t)$-Brownian motion on $[0,T]$ under $\mathbb Q$: for $0\le s\le t\le T$ and $u\in\mathbb R$,

$$\mathbb E_{\mathbb Q}\bigl[e^{iu(W_t-W_s)}\bigm|\mathcal F_s\bigr]=e^{-u^2(t-s)/2}\qquad\mathbb Q\text{-almost surely}.$$

For constant $\theta\equiv\mu$ this is [Girsanov's theorem for a constant drift](../has-law-sub-drift-with-density.md).

Application to Wright–Fisher diffusions. For genic selection without mutation, the drift $b(x)=\alpha x(1-x)$ and diffusion coefficient $\sigma(x)=\sqrt{x(1-x)}$ give $b/\sigma=\alpha\sqrt{x(1-x)}$, extended by $0$ at $x\in\{0,1\}$, which is bounded by $|\alpha|/2$; so $\theta_s=(b/\sigma)(X_s)$ satisfies the hypothesis along any $[0,1]$-valued path. With two-way mutation, the drift $\frac12\bigl(\vartheta_1(1-x)-\vartheta_2x\bigr)$ divided by $\sqrt{x(1-x)}$ is unbounded near $0$ when $\vartheta_1>0$ and near $1$ when $\vartheta_2>0$; there the bounded-drift hypothesis fails and a localization argument is required.

## Depends on

- [Exponential martingale for bounded integrands](exponential-martingale-for-bounded-integrands.md)
- [Multidimensional Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md): take $d=1$.
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Is Probability Measure with Density of lintegral eq one](../../bayesian-statistics/decision-theory/binary-unequal-cost-bayes-adapter/is-probability-measure-with-density-of-l.md): apply the normalization criterion to $Z_T$ on $\mathcal F_T$.
- [A finite reference measure is dominated by its integrable density exactly at positivity](../../../MeasureTheory/absolute-continuity-densities/weighted-measure-support/with-density-reverse-ac-iff-positive.md): $Z_T$ is strictly positive almost surely.
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md): identify the density on each $\mathcal F_t$ from the martingale identity for $Z$.
- [Martingale transfer by a density process](martingale-transfer-by-a-density-process.md): apply the criterion separately to the real and imaginary parts of $\exp(iuW_t+u^2t/2)$.
- [Itô's formula for Itô processes with locally integrable coefficients](ito-formula-for-ito-processes-time-dependent-loc.md)
- [Optional stopping theorem in continuous time](../../martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md): for the conditional identity at bounded stopping times; deterministic times need only the martingale property.

## Expansion

The following steps remain to be supplied for the stated filtration.

- Verify the density process and the right-continuous versions used in the transfer criterion. Give the bounded $\mathcal F_t$-measurable variable form of Bayes' formula, $\mathbb E_{\mathbb Q}[Y\mid\mathcal F_s]=\mathbb E_{\mathbb P}[YZ_t\mid\mathcal F_s]/Z_s$ for $s\le t$.
- Establish the Itô product rule and drift cancellation for $Z_t\exp(iuW_t+u^2t/2)$. Justify the true martingale step by square integrability of its stochastic integrand, using the second-moment bound for $Z$ on the whole interval.
- Deduce the conditional characteristic function and independent Gaussian increments, and verify continuity and adaptedness of $W$. Account for any augmentation used to construct the integrals and the return to the original filtration.
- Supply the two Wright–Fisher calculations. In the selection case distinguish the pathwise bound from progressive measurability, which requires a progressive input process. In the mutation case distinguish the absence of a uniform bound on the state space from the behavior along a particular path.

## Sources

- Andreas Eberle, [*Introduction to Stochastic Analysis*](https://uni-bonn.sciebo.de/s/kzTUFff5FrWGAay/download?path=%2F&files=IntroStochAnalysis2025.pdf), University of Bonn lecture notes, version of July 14, 2025, §7.3, Theorem 7.12 and (7.18)–(7.20), pp. 133–135, and the bounded-drifts example, p. 136, for the Brownian shift and density in the notes' stochastic integral setting (see (3.27), p. 41). The proof of Theorem 4.15, pp. 62–63, gives the conditional characteristic function step. These citations do not cover the Wright–Fisher application.
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), <https://link.springer.com/book/10.1007/978-3-662-06400-9>, Girsanov's theorem (statement and proof) (not read; unverified).
