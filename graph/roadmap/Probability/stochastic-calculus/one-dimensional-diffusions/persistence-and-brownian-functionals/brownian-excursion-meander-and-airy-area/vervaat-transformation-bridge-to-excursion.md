# Vervaat's transformation from Brownian bridge to Brownian excursion

Cyclically shifting a standard Brownian bridge on $[0, 1]$ so that its almost surely unique minimum moves to the origin produces a standard normalized Brownian excursion independent of the location of the minimum.

Let $b = (b(t))_{t \in [0, 1]}$ be a standard Brownian bridge on $[0, 1]$ ($b(0) = b(1) = 0$). Almost surely, $b$ attains its global minimum $m_b = \min_{0 \le t \le 1} b(t)$ at a unique time $\tau_{\min} \in (0, 1)$. Define the **Vervaat transform** $V(b) \in C([0, 1])$ by

$$
V(b)(t) = b\bigl((\tau_{\min} + t) \bmod 1\bigr) - b(\tau_{\min}) \qquad (0 \le t \le 1),
$$

where $u \bmod 1 = u - \lfloor u \rfloor \in [0, 1)$ for $u \in \mathbb{R}$ and $V(b)(1) = 0$ (continuous because $b(0) = b(1) = 0$).

**Excursion law and independence.** The process $V(b)$ has the law of the standard normalized Brownian excursion $e$ on $[0, 1]$, and the minimizing time $\tau_{\min}$ is uniformly distributed on $[0, 1]$ and independent of $V(b)$.

**Consequences for area and maximum.** In particular, the area and maximum of the Brownian excursion satisfy the exact distributional identities

$$
\int_0^1 e(t)\,dt \stackrel{d}{=} \int_0^1 b(t)\,dt - \min_{0 \le t \le 1} b(t), \qquad \max_{0 \le t \le 1} e(t) \stackrel{d}{=} \max_{0 \le t \le 1} b(t) - \min_{0 \le t \le 1} b(t).
$$

## Depends on

- [Standard normalized Brownian excursion](normalized-brownian-excursion.md)
- [Brownian bridge from x to y](../../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/brownian-bridge-barriers/brownian-bridge.md)

## Proof depends on

- [Standard normalized Brownian excursion](normalized-brownian-excursion.md)
- [Brownian bridge from x to y](../../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/brownian-bridge-barriers/brownian-bridge.md)

## Sources

- W. Vervaat, *A relation between Brownian bridge and Brownian excursion*, Ann. Probab. 7(1) (1979), 143–149, Theorem 1, [Project Euclid](https://doi.org/10.1214/aop/1176995155).
- P. Biane, *Relations entre pont et excursion du mouvement brownien réel*, Ann. Inst. H. Poincaré Probab. Statist. 22(1) (1986), 1–7, [NUMDAM](https://www.numdam.org/item/AIHPB_1986__22_1_1_0/).
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer (1999), Chapter XII, [Springer](https://doi.org/10.1007/978-3-662-06400-9).
