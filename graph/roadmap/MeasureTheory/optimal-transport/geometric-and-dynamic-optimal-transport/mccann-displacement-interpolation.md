# McCann's displacement interpolation

Given two probability measures $\mu_0, \mu_1 \in \mathcal{P}_2(\mathbb{R}^d)$, McCann's displacement interpolation transports mass linearly along the optimal quadratic coupling via $\mu_t = ((1 - t)\pi_1 + t\pi_2)_\# \pi$ (or $((1 - t)\mathrm{id} + t \nabla\psi)_\# \mu_0$ when $\mu_0 \ll \mathcal{L}^d$), tracing a geodesic in $(\mathcal{P}_2(\mathbb{R}^d), W_2)$.

Let $d \ge 1$ and let $\mu_0, \mu_1 \in \mathcal{P}_2(\mathbb{R}^d)$ be Borel probability measures with finite second moments. For any optimal coupling $\pi \in \Pi(\mu_0, \mu_1)$ minimizing the quadratic cost $\int_{\mathbb{R}^d \times \mathbb{R}^d} |x - y|^2\, d\pi(x, y)$, define the linear interpolation map $e_t : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$ by $e_t(x, y) := (1 - t) x + t y$ for $t \in [0, 1]$. The **McCann displacement interpolation** associated with $\pi$ is the curve of probability measures

$$
\mu_t := (e_t)_\# \pi \in \mathcal{P}_2(\mathbb{R}^d) \qquad (t \in [0, 1]).
$$

When $\mu_0$ is absolutely continuous with respect to Lebesgue measure $\mathcal{L}^d$, the unique optimal coupling is $\pi = (\mathrm{id}, \nabla\psi)_\# \mu_0$ by [Brenier's theorem](../brenier-s-theorem/brenier.md), and the unique displacement interpolant takes the pushforward form

$$
\mu_t = \bigl((1 - t)\,\mathrm{id} + t \nabla\psi\bigr)_\# \mu_0 \qquad (t \in [0, 1]).
$$

Moreover, if $\mu_0 \ll \mathcal{L}^d$, then $\mu_t \ll \mathcal{L}^d$ for every $t \in [0, 1)$ (and for $t = 1$ if $\mu_1 \ll \mathcal{L}^d$).

## Depends on

- [Brenier's theorem](../brenier-s-theorem/brenier.md)
- [Wasserstein distance of order $p$](../wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Brenier's theorem](../brenier-s-theorem/brenier.md)

## Sources

- R. J. McCann, [*A convexity principle for interacting gases*](https://doi.org/10.1006/aima.1997.1634), Adv. Math. 128(1) (1997), 153–179: Section 1.
- C. Villani, [*Topics in Optimal Transportation*](https://doi.org/10.1090/gsm/058), AMS, 2003: Chapter 5, Section 5.1.
