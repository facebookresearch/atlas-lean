# Weak solution of a scalar Itô equation

Let $b,\sigma:\mathbb R\to\mathbb R$ be Borel functions. A *weak solution* of

$$
dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t
$$

consists of a filtered probability space $(\Omega,\mathcal A,P,(\mathcal F_t)_{t\ge0})$ and two real processes $X,B$ on it, with the following properties:

- $B$ is a standard Brownian motion relative to $(\mathcal F_t)$: it is adapted and $B_t-B_s$ is independent of $\mathcal F_s$ for $0\le s\le t$.
- $X$ is continuous and adapted. Almost surely, for every $t\ge0$,

    $$
    \int_0^t \bigl(|b(X_s)|+\sigma(X_s)^2\bigr)\,ds<\infty,
    \qquad X_t=X_0+\int_0^t b(X_s)\,ds+\int_0^t\sigma(X_s)\,dB_s.
    $$

Use the continuous version of the [localized Itô integral](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md), taking the integral on the completed filtered space. The filtration supplied with the solution need not be complete or right-continuous.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Adapted real process](../markov-properties-and-paths-of-brownian-motion/markov-property-of-processes-with-independent-in/bm-adapted.md)
- [Standard Brownian motion in dimension one](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)
- [Brownian motion relative to a filtration](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Independent increments with respect to a filtration](../markov-properties-and-paths-of-brownian-motion/markov-property-of-processes-with-independent-in/bm-indep-increments.md)
- [Completion of a measure](../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Localized Itô integral and integrals up to stopping times](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)

## Proof depends on

None (definition).

## Sources

- E. Theewis, *The Yamada–Watanabe–Engelbert theorem for SPDEs in Banach spaces*, Electronic Journal of Probability (2026). Numbering follows [arXiv:2502.00189v4](https://arxiv.org/abs/2502.00189v4), §1.2, pp. 8–9, Assumption 2.1, Lemma 2.2, conditions (1) and (4) on pp. 11–12, Definition 2.5 and Remarks 2.9 and 3.2. Here the state and noise are real, the path space is $C([0,\infty),\mathbb R)$, and the coefficients depend only on the current state.
