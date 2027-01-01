# Williams's decomposition of Brownian motion killed at zero

A Brownian motion started at $-a < 0$ and killed at $0$ splits at its minimum into two independent three-dimensional Bessel pieces, its minimum $\gamma$ satisfies $\mathbb P(\gamma < -x) = a/x$ for $x \ge a$, and its path after its last visit to $-a$ is, shifted by $a$, a three-dimensional Bessel process run until it reaches $a$.

Fix $a > 0$. Let $(X_t)_{0 \le t < \zeta}$ be a real Brownian motion started at $X_0 = -a$ and killed at $\zeta = \inf\{t \ge 0 : X_t = 0\}$ (finite almost surely). Let

$$
\gamma = \inf\{X_t : 0 \le t < \zeta\}, \qquad \sigma = \sup\{s < \zeta : X_s = -a\}.
$$

Write $\mathrm{BES}^y(3)$ for the [three-dimensional Bessel process](three-dimensional-bessel-process.md) started at $y \ge 0$. Then:

1. Almost surely there is a unique time $\rho \in [0, \zeta)$ with $X_\rho = \gamma$.
2. For every $x \ge a$, $\mathbb P(\gamma < -x) = a/x$.
3. Conditionally on $\gamma$, the pre-minimum process $(X_t)_{0 \le t \le \rho}$ and the post-minimum process $(X_{t + \rho})_{0 \le t < \zeta - \rho}$ are independent.
4. Conditionally on $\gamma$, the process $(-X_t)_{0 \le t \le \rho}$ is a $\mathrm{BES}^a(3)$ process stopped on reaching $-\gamma$.
5. Conditionally on $\gamma$, the process $(X_{t + \rho} - \gamma)_{0 \le t < \zeta - \rho}$ is a $\mathrm{BES}^0(3)$ process stopped on reaching $-\gamma$.
6. The process $(a + X_{t + \sigma})_{0 \le t < \zeta - \sigma}$ is a $\mathrm{BES}^0(3)$ process stopped on first reaching $a$.

## Depends on

- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Three-dimensional Bessel process](three-dimensional-bessel-process.md)

## Proof depends on

- [Williams's path decomposition at the minimum of a regular diffusion](williams-path-decomposition-at-the-minimum-of-a-regular-diffusion.md)
- [Three-dimensional Bessel process](three-dimensional-bessel-process.md)
- [Strong Markov property of the three-dimensional Bessel process](strong-markov-property-of-the-three-dimensional-bessel-process.md)
- [The three-dimensional Bessel diffusion with entrance at zero](three-dimensional-bessel-diffusion-with-entrance-at-zero.md)

## Sources

- L. C. G. Rogers, *Williams' characterisation of the Brownian excursion law: proof and applications*, Séminaire de Probabilités XV, Lecture Notes in Mathematics 850, Springer (1981), 227–250, [Numdam](http://www.numdam.org/item/SPS_1981__15__227_0/), Section 3, equations (23)–(26) (pp. 238–239), obtained there from Theorem 3.4 with $A = -\infty$, $B = 0$ and $b = -a$.
- D. Williams, *Path decomposition and continuity of local time for one-dimensional diffusions I*, Proc. London Math. Soc. (3) 28 (1974), 738–768, Theorem 2.4 (not read; unverified).
