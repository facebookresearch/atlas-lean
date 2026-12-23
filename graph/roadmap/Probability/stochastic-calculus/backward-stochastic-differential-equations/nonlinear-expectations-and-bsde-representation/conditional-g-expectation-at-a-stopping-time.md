# Conditional g-expectation at a stopping time

Let $T > 0$ and let $(\mathcal{F}_t)_{0 \le t \le T}$ be the [augmented filtration](../is-augmented-brownian-filtration.md) of a real Brownian motion $B$ on a complete probability space $(\Omega, \mathcal{F}, P)$. Take a [driver](g-expectation.md) independent of $y$, written $g(t,z)$: it is progressive for each $z$, vanishes at $z=0$ and is uniformly Lipschitz in $z$.

For $X \in L^2(\Omega, \mathcal{F}_T, P)$, take the [BSDE solution](../is-bsdesolution.md) $(Y^X,Z^X)$ with continuous $Y^X$, terminal value $X$ and driver $g$:

$$
Y^X_t = X + \int_t^T g(s,Z^X_s)\,ds - \int_t^T Z^X_s\,dB_s, \qquad 0 \le t \le T.
$$

Let $\tau$ be a stopping time with values in $[0,T]$ and $\mathcal{F}_\tau$ its stopping-time $\sigma$-algebra. The *conditional g-expectation of $X$ at $\tau$* is the stopped value of this continuous process:

$$
\mathcal{E}_g[X \mid \mathcal{F}_\tau](\omega) = Y^X_{\tau(\omega)}(\omega) \quad \text{for almost every } \omega.
$$

## Depends on

- [Augmented Brownian filtration](../is-augmented-brownian-filtration.md): the filtration for both the equation and the stopping time.
- [g-expectation](g-expectation.md): the driver and the conditional process at deterministic times.
- [Solution of a one-dimensional BSDE](../is-bsdesolution.md): the pair $(Y^X,Z^X)$.

## Proof depends on

- [Existence and uniqueness for BSDEs with Lipschitz generators](../bsde-exists-unique.md): the choice of a solution with continuous first component.

## Sources

- E. Bayraktar and S. Yao, [*Optimal stopping for non-linear expectations—Part I*](https://sites.pitt.edu/~songyao/OSNE_part1.pdf), *Stochastic Processes and their Applications* 121 (2011), 185–211, §1.1 (p. 188), for the probability space, stopping times and process spaces.
- E. Bayraktar and S. Yao, [*Optimal stopping for non-linear expectations—Part II*](https://sites.pitt.edu/~songyao/OSNE_part2.pdf), *Stochastic Processes and their Applications* 121 (2011), 212–264, §5.1, (5.1)–(5.4), Remark 5.1 and (5.9) (pp. 224–226), and the proof of Proposition 5.2 (pp. 254–255, the stopped value $\Gamma^{\xi,g_2}_\nu$ used in (5.9)). This is the case of one Brownian coordinate.
