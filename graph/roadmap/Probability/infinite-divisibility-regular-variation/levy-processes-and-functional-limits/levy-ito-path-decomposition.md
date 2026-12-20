# Lévy–Itô path decomposition

Every $\mathbb{R}^d$-valued Lévy process decomposes almost surely into a linear drift, a centered Brownian motion with covariance $A$, a compound Poisson process of large jumps, and an $L^2$-compensated martingale of small jumps.

Let $X = (X_t)_{t \ge 0}$ be an $\mathbb{R}^d$-valued Lévy process with generating triplet $(b, A, \nu)$ and jump Poisson random measure $N$ with compensated measure $\tilde{N}(ds, dx) = N(ds, dx) - ds\,\nu(dx)$. Then there exists a centered Brownian motion $B^A$ on $\mathbb{R}^d$ with covariance matrix $A$, independent of $N$, such that almost surely for all $t \ge 0$,

$$
X_t = b t + B_t^A + \int_{(0, t] \times \{\|x\| > 1\}} x\, N(ds, dx) + \lim_{\varepsilon \downarrow 0} \int_{(0, t] \times \{\varepsilon < \|x\| \le 1\}} x\, \tilde{N}(ds, dx),
$$

where the compensated small-jump integral converges uniformly on compact time intervals almost surely (and in $L^2$) to a pure-jump square-integrable martingale with mean $0$ and covariance $t \int_{\{\|x\| \le 1\}} x x^\top \nu(dx)$. The four summands (deterministic drift, Gaussian part, large jumps, compensated small jumps) are mutually independent.

## Depends on

- [Existence of Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Multivariate Lévy–Khintchine representation and uniqueness of the generating triplet](levy-khintchine-uniqueness-and-multivariate.md)
- [Poisson random measure of jumps of a Lévy process](poisson-random-measure-of-levy-jumps.md)

## Proof depends on

- [Existence of Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Multivariate Lévy–Khintchine representation and uniqueness of the generating triplet](levy-khintchine-uniqueness-and-multivariate.md)
- [Poisson random measure of jumps of a Lévy process](poisson-random-measure-of-levy-jumps.md)

## Sources

- K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), [Cambridge University Press](https://www.cambridge.org/9780521553025), Chapter 4, Theorem 19.2 and Theorem 19.3 (pp. 120–126).
- J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press (1996), [Cambridge University Press](https://www.cambridge.org/9780521646321), Chapter I, Section 1.
