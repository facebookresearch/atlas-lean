# Localization at inverse levels of a continuous compensator

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},P)$ be a filtered probability space with a right-continuous filtration containing all null sets at time zero. Let $N$ be an adapted, right-continuous counting process starting at zero with unit jumps and finite counts on bounded intervals. Let $A$ be continuous, adapted and nondecreasing, with $A_0=0$ and $A_t\to\infty$ almost surely. Assume only that $N-A$ is a local martingale. For $u\ge0$ define the inverse level

$$
\tau_u=\inf\{t\ge0:A_t>u\},\qquad \inf\varnothing=\infty.
$$

Write $Y_u=N_{\tau_u}$ on paths where the clock diverges, with $Y_u=0$ on the exceptional null set.

The one-clock problem is to establish the counting-process properties of $Y$ (adapted to $(\mathcal F_{\tau_u})_{u\ge0}$, starting at zero, right-continuous with unit jumps) and the **true** martingale property of $(Y_u-u)_{u\ge0}$ for that filtration. No integrability of the unstopped counts is assumed.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Local martingales and localization](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Hitting times of open sets by right-continuous adapted processes](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/open-set-hitting-times-of-right-continuous-proc.md)
- [Optional stopping for right-continuous martingales](../../martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [Optional quadratic variation of a compensated count](optional-variation-of-a-compensated-count.md)
- [Predictable quadratic variation of a compensated count](predictable-variation-of-a-compensated-count.md)
- [Uniform integrability](../../martingales/uniform-integrability/uniform-integrability.md)

## Expansion

- A source covering the one-clock problem under the local martingale hypothesis.
- Stopping at unbounded inverse levels and uniform integrability on bounded clock intervals.
- The stopped filtration, jumps and flat intervals of $A$, including the initial level.

## Background

- [Meyer's inverse-bracket time change](meyer-inverse-bracket-time-change.md) concerns true martingales, not the local martingale hypothesis here.

## Sources

- G. Pang, R. Talreja and W. Whitt, *Martingale proofs of many-server heavy-traffic limits for Markovian queues*, Probability Surveys 4 (2007), 193–267, [§§3.1–3.3, pp. 206–211](https://www.columbia.edu/~ww2040/PangTalrejaWhitt2007pub.pdf#page=14), for counting processes and localization.
- P.-A. Meyer, *Démonstration simplifiée d’un théorème de Knight*, Séminaire de probabilités (Strasbourg) 5 (1971), 191–195, [p. 191, footnote, and Theorem 2′, p. 195](https://www.numdam.org/item/SPS_1971__5__191_0.pdf#page=2), for the inverse convention and the true-martingale comparison.
