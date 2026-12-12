# Dyadic upper approximations of bounded stopping times

Let $(\mathcal F_t)_{t\ge0}$ be a filtration on a measurable space, and let $\theta$ be a stopping time with $0\le\theta\le T$ for a finite constant $T\ge0$. For each integer $k\ge0$, put

$$\theta_k=2^{-k}\bigl(\lfloor 2^k\theta\rfloor+1\bigr).$$

Each $\theta_k$ is a stopping time relative to the dyadic filtration $(\mathcal F_{j2^{-k}})_{j\ge0}$, taking values on the level-$k$ dyadic grid. The sequence is non-increasing with pointwise limit $\theta_k\downarrow\theta$. Rounding preserves order: if $\sigma\le\tau$ are bounded stopping times, then $\sigma_k\le\tau_k$ at each level. No right-continuity or completeness of the filtration is needed.

## Depends on

- [Filtrations and stopping times](filtrations-and-stopping-times.md)

## Sources

- P. J. C. Spreij, [*Stochastic integration*](https://staff.fnwi.uva.nl/p.j.c.spreij/onderwijs/master/si.pdf), May 17, 2024: the proof of Theorem 2.8 (p. 9) defines the dyadic approximation from above $T_n=2^{-n}\lfloor 2^nT+1\rfloor$, and Exercise 2.6 asks to show these are stopping times relative to $(\mathcal F_{k2^{-n}})_{k\ge0}$ forming a non-increasing sequence with pointwise limit $T$; the proof also records $T_n\ge S_n$ for $S\le T$.
