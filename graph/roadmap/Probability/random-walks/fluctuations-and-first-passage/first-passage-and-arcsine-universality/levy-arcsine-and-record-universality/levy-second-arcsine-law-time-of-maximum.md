# Lévy's second arcsine law for the time of the maximum

For a standard one-dimensional Brownian motion on $[0, t]$, the almost surely unique time $A_t \in [0, t]$ at which $B$ attains its maximum on $[0, t]$ has rescaled law $A_t / t \sim \operatorname{Arcsine}(0, 1)$.

Let $(B_s)_{s \ge 0}$ be a standard real Brownian motion with continuous sample paths and $B_0 = 0$, and let $M_t = \sup_{0 \le s \le t} B_s$ for $t > 0$. Almost surely there is a unique time $A_t \in [0, t]$ such that $B_{A_t} = M_t$. Then $A_t / t$ follows the standard arcsine distribution on $[0, 1]$: for every $u \in [0, 1]$,

$$
\mathbb{P}(A_t \le u t) = \frac{2}{\pi} \arcsin(\sqrt{u}).
$$

Via Lévy's identity $(M_s - B_s)_{s \ge 0} \stackrel{d}{=} (|B_s|)_{s \ge 0}$, the time $A_t$ of the last attainment of the maximum on $[0, t]$ has the exact same law as the last zero $g_t = \sup\{s \in [0, t] : B_s = 0\}$ of $|B|$.

## Depends on

- [Arcsine distribution on the unit interval](arcsine-distribution.md)
- [The running maximum has the law of $|B_t|$](../../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/map-i-sup-eq-map-abs.md)

## Proof depends on

- [Lévy's first arcsine law for the last visit to zero](levy-first-arcsine-law-last-zero.md)
- [Lévy's identity for reflected Brownian motion and local time](../../../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/levy-identity-reflected-brownian-motion-and-local-time.md)
- [The running maximum has the law of $|B_t|$](../../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/map-i-sup-eq-map-abs.md)

## Sources

- P. Lévy, *Sur certains processus stochastiques homogènes*, Compositio Math. 7 (1940), 283–339, [NUMDAM](https://www.numdam.org/item/CM_1940__7__283_0/).
- P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press (2010), Chapter 5, [Cambridge University Press](https://doi.org/10.1017/CBO9780511750489).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), Chapter 2, [Springer](https://doi.org/10.1007/978-1-4612-0949-2).
