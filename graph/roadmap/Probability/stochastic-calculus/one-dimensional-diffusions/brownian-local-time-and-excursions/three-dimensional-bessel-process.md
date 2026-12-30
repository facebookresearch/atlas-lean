# Three-dimensional Bessel process

The three-dimensional Bessel process started at $x \ge 0$ is the Euclidean norm of a three-dimensional Brownian motion started at a point at distance $x$ from the origin.

Let $x \ge 0$ and let $W = (W^1, W^2, W^3)$ be a [three-dimensional Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md) started at the point $(x, 0, 0)$. The **three-dimensional Bessel process started at $x$**, written $\mathrm{BES}^x(3)$, is the process

$$
R_t = \|W_t\| = \sqrt{(W^1_t)^2 + (W^2_t)^2 + (W^3_t)^2}, \qquad t \ge 0,
$$

and the law of $\mathrm{BES}^x(3)$ is the law of $(R_t)_{t \ge 0}$ on the space $C([0, \infty), [0, \infty))$ of continuous paths. Taking the starting point $(x, 0, 0)$ is this definition's convention. For $x = 0$, $R$ is the norm of a standard three-dimensional Brownian motion and starts at $0$; for every $x \ge 0$, $R_t \ge 0$ for all $t \ge 0$.

## Depends on

- [$d$-dimensional Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)

## Proof depends on

None.

## Sources

- J. Pitman and M. Yor, *Decomposition at the maximum for excursions and bridges of one-dimensional diffusions*, in *Itô's Stochastic Calculus and Probability Theory* (N. Ikeda, S. Watanabe, M. Fukushima and H. Kunita, eds.), Springer (1996), 293–310, Section 1 (a $\mathrm{BES}(\delta)$ process for a positive integer $\delta$ as the radial part of a $\delta$-dimensional Brownian motion), authors' copy: [PDF](https://www.stat.berkeley.edu/~pitman/agreement.pdf).
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter XI, Section 1 (not read; unverified).
