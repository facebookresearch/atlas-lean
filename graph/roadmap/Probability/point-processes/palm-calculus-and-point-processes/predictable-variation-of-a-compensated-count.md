# Predictable quadratic variation of a compensated count

On a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},P)$, assume the filtration is right-continuous and $\mathcal F_0$ contains all null sets. Let $N$ be an adapted, nondecreasing, integer-valued càdlàg process starting at zero, with unit jumps and almost surely finite counts at each finite time. Let $A$ be its continuous compensator, an adapted nondecreasing process starting at zero for which $M=N-A$ is a local martingale.

The formalization goals are local square integrability of $M$, bounded variation of its paths on bounded intervals, and the following identity for its predictable quadratic variation:

$$
\langle M,M\rangle_t=A_t,\qquad t\ge0.
$$

The angle bracket denotes the predictable increasing process starting at zero that compensates $M^2$: after localization, the stopped martingale is square-integrable and its square minus the stopped bracket is a martingale.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Local martingales and localization](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Function of bounded variation on a set](../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)

## Proof depends on

- [Optional quadratic variation of a compensated count](optional-variation-of-a-compensated-count.md)

## Expansion

- Predictable brackets of locally square-integrable martingales with jumps.
- Compensators of optional quadratic variations.
- Uniqueness of compensators under localization.

## Sources

- G. Pang, R. Talreja and W. Whitt, *Martingale proofs of many-server heavy-traffic limits for Markovian queues*, Probability Surveys 4 (2007), 193–267, [Appendix A, Lemma A.3, p. 267, continuous-compensator case (144)](https://www.columbia.edu/~ww2040/PangTalrejaWhitt2007pub.pdf#page=75); §§3.1–3.3, pp. 206–211, especially pp. 209–210 for the two brackets and their compensator relation.
