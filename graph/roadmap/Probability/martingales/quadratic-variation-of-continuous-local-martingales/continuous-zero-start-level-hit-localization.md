# Level hitting times localize a continuous local martingale from zero

Let $(\mathcal F_t)$ satisfy the usual conditions and let $M$ be a real continuous local martingale in the full stopped-process convention with $M_0=0$ almost surely. For each integer $n\ge1$ set $\tau_n=\inf\{t\ge0:|M_t|\ge n\}$, with $\inf\varnothing=\infty$. Then $(\tau_n)$ is a nondecreasing sequence of stopping times tending to infinity almost surely, and $M^{\tau_n}$ is a true martingale with $|M_{t\wedge\tau_n}|\le n$ for every $t\ge0$ almost surely. In particular each stopped martingale is uniformly integrable.

## Depends on

- [Local martingales and localization](local-martingales-and-localization.md)
- [Filtrations and stopping times](../stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Optional stopping at two bounded times for continuous martingales](../optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Stopping a right-continuous martingale](stopping-a-right-continuous-martingale.md) for the stopped-process identity at the common minima.

## Proof sketch

The running supremum of $|M|$ up to a fixed time can be tested on a countable dense set by continuity and is measurable in the filtration at that time. Its level event equals $\{\tau_n\le t\}$ since the maximum on a compact time interval is attained. A continuous path starting at zero cannot overshoot the level at its first hit. Each compact time interval has finite path maximum, so the hitting times increase to infinity.

Take a prior localizing sequence $(T_k)$. For fixed $n$ and $s\le t$, apply optional sampling to the true martingale $M^{T_k}$ at the bounded horizons $s\wedge\tau_n$ and $t\wedge\tau_n$. This gives the martingale identity in $\mathcal F_s$ for the process stopped at $T_k\wedge\tau_n$, by the stopped-process argument. The pathwise bound $n$ also holds for this doubly stopped process. Since $T_k\to\infty$ almost surely, dominated convergence in the identities against events of $\mathcal F_s$ gives the martingale identity for $M^{\tau_n}$. The same bound gives uniform integrability.

## Extension to check separately

For a bounded but not necessarily zero start, supply a separate level-hit statement and proof covering time-zero hits. In particular, one cannot use the zero-start bound $n$ on paths starting above level $n$; the raw stopped process keeps its initial value there. No bound of this form is asserted for arbitrary starts or for paths that can jump across a level.

## Sources

- P. S. Dey, [MATH 562, Lecture 11: Local Martingale](https://psdey.web.illinois.edu/MATH562FA23/lec11.pdf), University of Illinois, Fall 2023, §11.1, Proposition 11.2(iii) (p. 11–1), for the continuous zero-start level-hit statement in Definition 11.1's uniformly integrable convention.
- P. J. C. Spreij, [*Stochastic integration*](https://staff.fnwi.uva.nl/p.j.c.spreij/onderwijs/master/si2.pdf), May 11, 2007, §4, Propositions 4.3 and 4.5 (p. 23), for equivalence of raw and uniformly integrable localizing sequences at a zero start under the usual conditions, and for existence of bounded stopped martingales there.
