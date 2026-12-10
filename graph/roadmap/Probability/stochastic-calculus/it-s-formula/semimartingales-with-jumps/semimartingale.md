# Semimartingale

Let $(\mathcal F_t)_{t \ge 0}$ be a filtration on a probability space $(\Omega, \mathcal A, P)$, right-continuous as in the definition of a [local martingale](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md). A local martingale $M$ is *strict* if it has a localizing sequence $(T_n)$ such that, for every $n$,

$$\sup\{|\Delta M_t(\omega)| : 0 \le t \le T_n(\omega),\ \omega \in \Omega\} < \infty.$$

A real-valued $(\mathcal F_t)$-adapted process $(X_t)_{t \ge 0}$ is an $(\mathcal F_t)$ *semimartingale* if it has a decomposition

$$X_t = X_0 + M_t + A_t, \qquad t \ge 0,$$

into a strict local martingale $M$ with càdlàg paths and an adapted process $A$ whose paths are càdlàg and of [finite variation](../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md) on every bounded interval, with $M_0 = A_0 = 0$.

## Depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md): local martingales and localizing sequences.
- [Function of bounded variation on a set](../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md): finite variation.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- A. Eberle, *Stochastic Analysis*, lecture notes, University of Bonn, version of November 1, 2019, <https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf>, Chapter 6, Definition 6.1 (semimartingales; p. 102, before Section 6.1), and Section 6.2, Definition 6.11 (strict local martingales).
