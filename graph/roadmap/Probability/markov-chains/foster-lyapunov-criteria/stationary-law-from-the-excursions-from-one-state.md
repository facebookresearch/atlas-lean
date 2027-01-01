# Stationary law from the excursions from a state that is reached almost surely

Let $P$ be the transition matrix of a discrete-time Markov chain $(X_t)_{t\ge0}$ on a countable state space $S$, write $P_z$ and $E_z$ for the law and the expectation of the chain started at $z$, and let $o\in S$. Put, with the value $\infty$ if there is no such $t$,

$$
\sigma=\inf\{t\ge0:X_t=o\},\qquad \tau=\inf\{t\ge1:X_t=o\},\qquad \mu(z)=E_o\bigl[\#\{0\le t<\tau:X_t=z\}\bigr]\quad(z\in S).
$$

Suppose that $P_z(\sigma<\infty)=1$ for every $z\in S$ and that $E_o[\tau]<\infty$. Then:

1. $\sum_{z\in S}\mu(z)P(z,y)=\mu(y)$ for every $y\in S$, $\mu(o)=1$ and $\sum_{z\in S}\mu(z)=E_o[\tau]$.
2. The chain has exactly one stationary probability $\pi$, and $\pi(z)=\mu(z)/E_o[\tau]$ for every $z\in S$. In particular $\pi(o)=1/E_o[\tau]$, and $\pi(z)>0$ if and only if $z$ can be reached from $o$, that is, $P^t(o,z)>0$ for some $t\ge0$; the time $t=0$ is allowed, so $o$ can be reached from $o$.

The chain need not be irreducible.

## Depends on

- [Markov chain construction theorem](../construction-of-markov-chains/markov-chain-construction.md)

## Proof depends on

- [Markov property, set-integral form](../markov-and-strong-markov-properties/markov-set-integral-shift.md), at a fixed time
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md), for the excursion sums as series of nonnegative terms
- [Continuity of measures from below and from above](../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md), from above for the finite measure $P_\pi$, for $P_\pi(\sigma>n)\to P_\pi(\sigma=\infty)$ in the uniqueness

## Expansion

Compare the statement with the results on excursion measures and stationary measures in a textbook on Markov chains.

## Related results

- [Stationary law from a return cycle](../stationary-laws-reversibility-and-absorption-in-finite-chains/stationary-law-from-return-cycle.md): the case of an irreducible chain on a finite state space.
- [Positive recurrence and stationary probability on a countable state space](stationary-probability-and-positive-recurrence.md): the case of an irreducible chain, without the formula for the other states.

## Sources

The statement in this form and its proof are derived here.
