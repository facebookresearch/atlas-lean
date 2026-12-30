# The three-dimensional Bessel process as a strong Markov diffusion

For every starting point $x \ge 0$, the three-dimensional Bessel process is a strong Markov process, and its law is that of the diffusion on $[0, \infty)$ with generator $\frac12 \frac{d^2}{dy^2} + \frac1y \frac{d}{dy}$ on $(0, \infty)$.

Let $x \ge 0$ and let $R$ be a [three-dimensional Bessel process](three-dimensional-bessel-process.md) started at $x$, with its natural filtration $(\mathcal F_t)_{t \ge 0}$. Then:

1. For every stopping time $T$ with $\mathbb P(T < \infty) > 0$, under $\mathbb P(\cdot \mid T < \infty)$ and conditionally on $R_T$, the process $(R_{T + t})_{t \ge 0}$ is independent of $\mathcal F_T$ and is a three-dimensional Bessel process started at $R_T$.
2. The law of $R$ is the law of the diffusion on $[0, \infty)$ started at $x$ whose [backward generator](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/diffusion-generator.md) on $(0, \infty)$ has drift $b(y) = 1/y$ and infinitesimal variance $a(y) = 1$, that is $u \mapsto \frac12 u'' + y^{-1} u'$.

## Depends on

- [Three-dimensional Bessel process](three-dimensional-bessel-process.md)
- [Backward generator of a one-dimensional diffusion](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/diffusion-generator.md)

## Proof depends on

- [$d$-dimensional Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)
- [Strong Markov property of Brownian motion](../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md)
- [Itô's formula for continuous semimartingales with bounded derivatives](../../it-s-formula/ito-formula-for-continuous-semimartingales-bound.md)

## Expansion

1. The strong Markov property of three-dimensional Brownian motion, from the one-dimensional page applied to the three independent coordinates, and the rotation invariance of its law, which makes the Euclidean norm a Markov function.
2. Itô's formula for $\|W_t\|$ away from $0$, which gives the generator, and uniqueness of the law of the diffusion with this generator started at $x \ge 0$, with $0$ an entrance boundary.

## Sources

- J. Pitman and M. Yor, *Decomposition at the maximum for excursions and bridges of one-dimensional diffusions*, in *Itô's Stochastic Calculus and Probability Theory* (N. Ikeda, S. Watanabe, M. Fukushima and H. Kunita, eds.), Springer (1996), 293–310, Section 3.1, equation (23) with $\delta = 3$ (the $\mathrm{BES}(\delta)$ process as a diffusion on $[0, \infty)$ with this generator, and for integer $\delta$ as the radial part of a $\delta$-dimensional Brownian motion), and Section 2.4 (the three-dimensional Bessel process as Brownian motion on $[0, \infty)$ conditioned to approach $\infty$ before $0$, through Doob's $h$-transforms), authors' copy: [PDF](https://www.stat.berkeley.edu/~pitman/agreement.pdf).
- L. C. G. Rogers, *Williams' characterisation of the Brownian excursion law: proof and applications*, Séminaire de Probabilités XV, Lecture Notes in Mathematics 850, Springer (1981), 227–250, [Numdam](http://www.numdam.org/item/SPS_1981__15__227_0/), Section 3, equations (24)–(26) (pp. 238–239), where three-dimensional Bessel processes are identified by this generator.
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter XI, Section 1 (not read; unverified).
