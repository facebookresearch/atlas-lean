# Brownian meander and Imhof's absolute-continuity relation

The standard Brownian meander is the rescaled post-last-zero segment of Brownian motion on $[0, 1]$, has a Rayleigh terminal law, and is absolutely continuous with respect to the three-dimensional Bessel process with explicit density $\sqrt{\pi/2}\,w(1)^{-1}$.

Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion with $B_0 = 0$, and let $g_1 = \sup\{t \in [0, 1] : B_t = 0\}$ (so $g_1 < 1$ almost surely). The **standard Brownian meander** $m = (m(u))_{u \in [0, 1]}$ is defined in $C([0, 1])$ by

$$
m(u) = \frac{|B_{g_1 + u(1 - g_1)}|}{\sqrt{1 - g_1}} \qquad (0 \le u \le 1).
$$

**Terminal Rayleigh law and positivity.** Almost surely $m(0) = 0$ and $m(u) > 0$ for all $u \in (0, 1]$, and the terminal position $m(1)$ has the standard Rayleigh probability density $f_{m(1)}(x) = x e^{-x^2 / 2}$ on $(0, \infty)$.

**Imhof's relation.** Let $\mathbb{Q}^{\mathrm{me}}$ denote the law of $m$ on $C([0, 1])$ and let $\mathbb{Q}^{\mathrm{BES3}}$ denote the law on $C([0, 1])$ of the three-dimensional Bessel process started at $0$ (defined as the Euclidean norm $\|W_t\|_2$ of a standard three-dimensional Brownian motion $W$ started at $0$). Then $\mathbb{Q}^{\mathrm{me}}$ is absolutely continuous with respect to $\mathbb{Q}^{\mathrm{BES3}}$ with Radon–Nikodym derivative

$$
\frac{d\mathbb{Q}^{\mathrm{me}}}{d\mathbb{Q}^{\mathrm{BES3}}}(w) = \sqrt{\frac{\pi}{2}}\,\frac{1}{w(1)} \qquad (w(1) > 0).
$$

## Depends on

- [Multidimensional Brownian motion](../../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Reflection principle](../../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/reflection-principle.md)
- [Law of the hitting time of a level](../../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/measure-hitting-le.md)

## Proof depends on

- [Standard normalized Brownian excursion](normalized-brownian-excursion.md)
- [Williams's characterisation of Itô's Brownian excursion measure](../../brownian-local-time-and-excursions/williams-characterisation-of-the-brownian-excursion-law.md)
- [Brownian transition density killed at a barrier](../../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/brownian-bridge-barriers/brownian-density-killed-at-a-barrier.md)

## Sources

- R. T. Durrett, D. L. Iglehart, and D. R. Miller, *Weak convergence to Brownian meander and Brownian excursion*, Ann. Probab. 5(1) (1977), 117–129, [Project Euclid](https://doi.org/10.1214/aop/1176995895).
- J.-P. Imhof, *Density factorizations for Brownian motion, meander and the three-dimensional Bessel process, and applications*, J. Appl. Probab. 21(3) (1984), 500–510, Theorem 1, [Cambridge Core](https://doi.org/10.2307/3213612).
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer (1999), Chapter XII, Section 4, [Springer](https://doi.org/10.1007/978-3-662-06400-9).
