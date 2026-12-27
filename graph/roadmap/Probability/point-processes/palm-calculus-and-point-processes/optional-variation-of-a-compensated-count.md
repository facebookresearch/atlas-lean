# Optional quadratic variation of a compensated count

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},P)$ be a filtered probability space with a right-continuous filtration containing all null sets at time zero. Let $N$ be an adapted, nondecreasing, integer-valued càdlàg process starting at zero, finite almost surely at each finite time, with every jump of size one. Suppose its compensator $A$ is continuous: $A$ is adapted, nondecreasing, starts at zero and makes $M=N-A$ a local martingale.

The formalization goals are local square integrability of $M$, bounded variation of its paths on bounded time intervals, and the following identity for its optional quadratic variation:

$$
[M]_t=N_t,\qquad t\ge0.
$$

Here local square integrability means that along a sequence of stopping times increasing almost surely to infinity the stopped processes are square-integrable martingales.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Local martingales and localization](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Function of bounded variation on a set](../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)
- [Quadratic covariation of semimartingales](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/quadratic-covariation-of-semimartingales.md)

## Proof depends on

- [Change of variables for functions of finite variation](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/change-of-variables-for-finite-variation-functions.md) for $F(x)=x^2$.

## Expansion

- Local square integrability for compensated unit-jump counts.
- Quadratic variation of paths of locally bounded variation.
- Squared jumps when the compensator is continuous.

## Sources

- G. Pang, R. Talreja and W. Whitt, *Martingale proofs of many-server heavy-traffic limits for Markovian queues*, Probability Surveys 4 (2007), 193–267, [Appendix A, Lemmas A.1 and A.2, p. 265, especially (136) and the continuous-compensator case (138)](https://www.columbia.edu/~ww2040/PangTalrejaWhitt2007pub.pdf#page=73); §§3.1–3.3, pp. 206–211, for conventions.
