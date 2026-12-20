# Quadratic variation of a projection with identity bracket matrix

Let $d\ge 1$ and let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space
with right-continuous filtration and all null sets in $\mathcal F_0$. Suppose $M=(M^1,\ldots,M^d)$ starts
at zero and its coordinates are continuous local martingales for this filtration. Suppose that, almost
surely, for all $t\ge0$ and $1\le j,k\le d$,

$$
\langle M^j,M^k\rangle_t=\delta_{jk}t,
$$

where the brackets are quadratic covariations and $\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.
For each $u\in\mathbb R^d$, the real process $Y_t=\sum_{j=1}^d u_jM^j_t$ is a continuous local martingale
for the same filtration, with quadratic variation

$$
\langle Y\rangle_t=\|u\|^2t\qquad(t\ge0)
$$

almost surely, where $\|u\|^2=\sum_{j=1}^d u_j^2$.

## Depends on

- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation and covariation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)

## Proof depends on

- [Optional stopping in continuous time](../../../martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md), for a common localizing sequence.
- [A continuous local martingale of finite variation is constant](../../../martingales/quadratic-variation-of-continuous-local-martingales/finite-variation-local-martingale-is-constant.md), for uniqueness of the compensator.

## Sources

- D. Chua, [*Part III — Stochastic Calculus and Applications*](https://dec41.user.srcf.net/notes/III_L/stochastic_calculus_and_applications.pdf), notes on R. Bauerschmidt's lectures, Lent 2018, §2.2, pp. 11–12 (filtration and localization), §2.5, p. 22, proposition (i)–(ii) (covariation), and §3.6, p. 35, the projection in the proof of Lévy's characterization.
