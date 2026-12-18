# Lévy's first arcsine law for the last visit to zero

For a standard one-dimensional Brownian motion on $[0, t]$, the last zero $g_t = \sup\{s \in [0, t] : B_s = 0\}$ rescaled by $t$ follows the standard arcsine distribution on $[0, 1]$.

Let $(B_s)_{s \ge 0}$ be a standard real Brownian motion with continuous sample paths and $B_0 = 0$. For any fixed $t > 0$, define the last visit to the origin before time $t$ by

$$
g_t = \sup\{s \in [0, t] : B_s = 0\}.
$$

Then $g_t / t$ has the standard arcsine distribution on $[0, 1]$: for every $u \in [0, 1]$,

$$
\mathbb{P}(g_t \le u t) = \frac{2}{\pi} \arcsin(\sqrt{u}) = \int_0^u \frac{dx}{\pi \sqrt{x(1 - x)}}.
$$

In particular, for every pair of times $0 < a < b$, the probability that Brownian motion avoids zero on $(a, b)$ is

$$
\mathbb{P}\bigl(B_s \neq 0 \text{ for all } s \in (a, b)\bigr) = \frac{2}{\pi} \arcsin\!\left(\sqrt{\frac{a}{b}}\right).
$$

## Depends on

- [Arcsine distribution on the unit interval](arcsine-distribution.md)
- [Law of the hitting time of a level](../../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/measure-hitting-le.md)

## Proof depends on

- [Arcsine distribution on the unit interval](arcsine-distribution.md)
- [Absolute continuity of the arcsine law](../arcsine-measure-absolutely-continuous.md)
- [The arcsine distribution gives full measure to the open unit interval](../ae-mem-ioo-arcsine-measure.md)
- [Cumulative distribution function of the arcsine law](../cdf-arcsine-measure.md)
- [Strong Markov property of Brownian motion](../../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md)
- [Reflection principle](../../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/reflection-principle.md)
- [Law of the hitting time of a level](../../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/measure-hitting-le.md)

## Sources

- P. Lévy, *Sur certains processus stochastiques homogènes*, Compositio Math. 7 (1940), 283–339, [NUMDAM](https://www.numdam.org/item/CM_1940__7__283_0/).
- P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press (2010), Chapter 5, [Cambridge University Press](https://doi.org/10.1017/CBO9780511750489).
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer (1999), Chapter III, [Springer](https://doi.org/10.1007/978-3-662-06400-9).
