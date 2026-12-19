# Stopping a right-continuous martingale

On a filtered probability space satisfying the usual conditions, let $X$ be a real martingale with right-continuous paths. For any stopping time $S$ (possibly infinite), $(X_{t\wedge S})_{t\ge0}$ is a martingale in the original filtration. No uniform integrability on the infinite time horizon is claimed.

Consequently, if $(T_n)$ localizes a right-continuous process $M$ in the full stopped-process convention and $(S_n)$ is any other nondecreasing sequence of stopping times tending to infinity almost surely, then $(T_n\wedge S_n)$ also localizes $M$.

## Depends on

- [Filtrations and stopping times](../stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Local martingales and localization](local-martingales-and-localization.md) for the localization consequence.

## Proof depends on

- [Bounded-time optional stopping for right-continuous martingales](../stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)

## Proof sketch

For $s\le t$ use optional sampling at the bounded stopping times $s\wedge S$ and $t\wedge S$. The stopped values are integrable and adapted by the bounded-time result (each is measurable at its stopped time, hence at its deterministic horizon). If $A\in\mathcal F_s$, the event $A\cap\{S>s\}$ is in $\mathcal F_{s\wedge S}$, so the stopped values have equal integrals on that event. On $A\cap\{S\le s\}$ the two values coincide. These identities give the martingale identity in $\mathcal F_s$. For the second claim, stop each true martingale $M^{T_n}$ at $S_n$; repeated stopping takes the minimum, and the common minima still increase to infinity almost surely.

## Sources

- P. J. C. Spreij, [*Stochastic integration*](https://staff.fnwi.uva.nl/p.j.c.spreij/onderwijs/master/si2.pdf), May 11, 2007, §2.2, Remark 2.9 and Corollary 2.10 (pp. 8–9), for bounded-time optional sampling and stopping a right-continuous process. Apply the stopped-submartingale result to both $X$ and $-X$.
- P. S. Dey, [MATH 562, Lecture 11: Local Martingale](https://psdey.web.illinois.edu/MATH562FA23/lec11.pdf), University of Illinois, Fall 2023, §11.1, property 3 (p. 11–1), for common minima in the continuous zero-start uniformly integrable setting. The full stopped-process consequence here follows by the right-continuous stopped-martingale argument above.
