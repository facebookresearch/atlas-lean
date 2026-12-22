# Chung's distribution of the Brownian excursion maximum and Kolmogorov's $|b|$ supremum law

The maximum $M_e = \sup_{0 \le t \le 1} e(t)$ of the normalized Brownian excursion satisfies Chung's dual Jacobi theta-series law with mean $\sqrt{\pi/2}$, contrasting with Kolmogorov's theta-series law for the supremum of $|b|$ on $[0, 1]$.

Let $e = (e(t))_{t \in [0, 1]}$ be a standard normalized Brownian excursion with global maximum $M_e = \sup_{0 \le t \le 1} e(t)$, and let $b = (b(t))_{t \in [0, 1]}$ be a standard Brownian bridge.

**Chung's theorem for the excursion maximum.** For every $x > 0$,

$$
\mathbb{P}(M_e \le x) = 1 - 2 \sum_{k=1}^{\infty} (4 k^2 x^2 - 1)\,e^{-2 k^2 x^2} = \frac{\sqrt{2}\,\pi^{5/2}}{x^3} \sum_{k=1}^{\infty} k^2 \exp\!\left(-\frac{\pi^2 k^2}{2 x^2}\right).
$$

The two series are linked by the Poisson summation formula for Jacobi's theta function, $\mathbb{E}[M_e] = \sqrt{\pi / 2}$, and by Vervaat's transformation $M_e$ has the exact law of the range $\sup_{t \in [0, 1]} b(t) - \inf_{t \in [0, 1]} b(t)$ of the Brownian bridge.

**Kolmogorov–Smirnov law for the supremum of $|b|$.** For every $x > 0$,

$$
\mathbb{P}\!\left(\sup_{0 \le t \le 1} |b(t)| \le x\right) = 1 + 2 \sum_{k=1}^{\infty} (-1)^k e^{-2 k^2 x^2} = \frac{\sqrt{2\pi}}{x} \sum_{k=1}^{\infty} \exp\!\left(-\frac{(2k - 1)^2 \pi^2}{8 x^2}\right).
$$

## Depends on

- [Standard normalized Brownian excursion](normalized-brownian-excursion.md)
- [Vervaat's transformation from Brownian bridge to Brownian excursion](vervaat-transformation-bridge-to-excursion.md)
- [Brownian bridge from x to y](../../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/brownian-bridge-barriers/brownian-bridge.md)

## Proof depends on

- [Standard normalized Brownian excursion](normalized-brownian-excursion.md)
- [Vervaat's transformation from Brownian bridge to Brownian excursion](vervaat-transformation-bridge-to-excursion.md)
- [Barrier crossing probability of a Brownian bridge](../../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/brownian-bridge-barriers/bridge-barrier-crossing-probability.md)

## Sources

- K. L. Chung, *Excursions in Brownian motion*, Ark. Mat. 14 (1976), 155–177, Section 7, [Project Euclid](https://doi.org/10.1007/BF02385832).
- P. Biane, J. Pitman, and M. Yor, *Probability laws related to the Jacobi theta and Riemann zeta functions, and Brownian excursions*, Bull. Amer. Math. Soc. 38(4) (2001), 435–465, Section 2, [AMS](https://doi.org/10.1090/S0273-0979-01-00912-0).
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), Chapter 2, [Wiley](https://doi.org/10.1002/9780470316962).
