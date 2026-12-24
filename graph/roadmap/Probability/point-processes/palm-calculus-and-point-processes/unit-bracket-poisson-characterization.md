# Poisson characterization by a unit bracket

Let $Q=(Q_t)_{t\ge0}$ be a real martingale on a filtered probability space, with $Q_0=0$ and $\mathbb E[Q_t^2]<\infty$ at each finite time $t$. Assume that $Q$ is purely discontinuous (its continuous martingale part vanishes), that every jump is $+1$, and that its predictable quadratic variation, the compensator of $Q^2$, satisfies

$$
\langle Q,Q\rangle_t=t,\qquad t\ge0.
$$

The formalization target is that $Q$ is a compensated Poisson process of rate one, meaning that $(Q_t+t)_{t\ge0}$ is a Poisson process of rate one.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Poisson process](../poisson-processes/is-poisson-process.md)

## Proof depends on

- [Change-of-variables formula for semimartingales with jumps](../../stochastic-calculus/it-s-formula/change-of-variables-formula-for-semimartingales-with-jumps.md)
- [Optional stopping for right-continuous martingales](../../martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [Characteristic function of the exponential distribution](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-clock-race-and-characteristic-function/char-fun-exp-measure.md)
- [Characteristic functions determine finite measures](../../characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)
- [Interarrival times of a counting process](../poisson-processes/interarrival.md)
- [Independent Poisson increments from exponential interarrivals](../poisson-processes/has-law-count-increments.md)
- [Exponential interarrivals give a Poisson process](../poisson-processes/is-poisson-process-count.md)

## Expansion

- Predictable quadratic variation of discontinuous square-integrable martingales.
- Optional stopping at the first jump.
- The law of the first waiting time.
- Independence of successive interarrival times.

## Sources

- P.-A. Meyer, *Démonstration simplifiée d’un théorème de Knight*, Séminaire de probabilités (Strasbourg) 5 (1971), 191–195, [Theorem 1′ and the first-jump argument, p. 194](https://www.numdam.org/item/SPS_1971__5__191_0.pdf#page=5).
- G. Pang, R. Talreja and W. Whitt, *Martingale proofs of many-server heavy-traffic limits for Markovian queues*, Probability Surveys 4 (2007), 193–267, [§3.2, pp. 208–209](https://www.columbia.edu/~ww2040/PangTalrejaWhitt2007pub.pdf#page=16), for square integrability and the predictable bracket.
