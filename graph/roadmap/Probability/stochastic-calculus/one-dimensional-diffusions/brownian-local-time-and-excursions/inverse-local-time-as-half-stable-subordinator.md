# Inverse Brownian local time as a $1/2$-stable subordinator

The right-continuous inverse $\tau_s = \inf\{t \ge 0 : L_t^0 > s\}$ of Brownian local time at $0$ is a $1/2$-stable subordinator with Laplace exponent $\Phi(\lambda) = \sqrt{2\lambda}$ and Lévy measure $(2\pi x^3)^{-1/2}\,dx$.

Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion with $B_0 = 0$ and Tanaka local time $L_t^0$ at $0$. For each $s \ge 0$, define the right-continuous inverse local time

$$
\tau_s := \inf\{t \ge 0 : L_t^0 > s\}.
$$

Then almost surely $\tau_s < \infty$ for all $s \ge 0$, each $\tau_s$ is a stopping time, and the process $(\tau_s)_{s \ge 0}$ is a $1/2$-stable subordinator with Laplace transform

$$
\mathbb{E}\bigl[e^{-\lambda \tau_s}\bigr] = \exp\bigl(-s \sqrt{2\lambda}\bigr), \qquad s \ge 0,\; \lambda \ge 0,
$$

zero drift, and Lévy measure $\Pi(dx) = (2\pi x^3)^{-1/2} \mathbf{1}_{(0, \infty)}(x)\, dx$. By Lévy's identity, $(\tau_s)_{s \ge 0}$ has the same law as the first-passage time process $(T_s)_{s \ge 0}$ where $T_s = \inf\{t \ge 0 : B_t > s\}$.

## Depends on

- [Subordinators and the Lévy–Khintchine Laplace exponent](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/subordinators-and-laplace-exponent.md)
- [$\alpha$-stable Lévy processes and self-similarity](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/alpha-stable-levy-processes-and-scaling.md)
- [Lévy's identity for reflected Brownian motion and local time](levy-identity-reflected-brownian-motion-and-local-time.md)

## Proof depends on

- [Strong Markov property of Brownian motion](../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md)
- [Reflection principle](../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/reflection-principle.md)
- [Subordinators and the Lévy–Khintchine Laplace exponent](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/subordinators-and-laplace-exponent.md)
- [Lévy's identity for reflected Brownian motion and local time](levy-identity-reflected-brownian-motion-and-local-time.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter VI, Section 2 and Chapter XII, Proposition 2.6.
- J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Graduate Texts in Mathematics 274, Springer (2016), [Springer](https://link.springer.com/book/10.1007/978-3-319-31089-3), Chapter 9, Proposition 9.9.
