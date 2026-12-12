# g-expectation

Let $B$ be a real Brownian motion on a probability space $(\Omega, \mathcal{F}, P)$, let $(\mathcal{F}_t)$ be its [augmented filtration](../is-augmented-brownian-filtration.md) and let $T > 0$. A *driver* is a function $g : \Omega \times [0, T] \times \mathbb{R} \times \mathbb{R}$ $\to \mathbb{R}$ such that

1. for each $(y, z)$ the process $g(\cdot, \cdot, y, z)$ is progressive with $E \int_0^T g(t, y, z)^2 \, dt < \infty$;
2. $g(\omega, t, y, 0) = 0$ for all $\omega$, $t$ and $y$;
3. there are constants $C_0, \mu > 0$ with

    $$
    |g(t, y_1, z_1) - g(t, y_2, z_2)| \le C_0 |y_1 - y_2| + \mu |z_1 - z_2|
    $$

    for all $y_1, y_2, z_1, z_2$.

For $X \in L^2(\Omega, \mathcal{F}_T, P)$ let $(y^X, z^X)$ be the [solution](../is-bsdesolution.md) of the backward equation $-dy^X_t = g(t, y^X_t, z^X_t)\, dt - z^X_t \, dB_t$ with $y^X_T = X$. The *g-expectation* of $X$ is $\mathcal{E}_g[X] = y^X_0$, and its *conditional g-expectation* given $\mathcal{F}_t$ is $\mathcal{E}_g[X \mid \mathcal{F}_t] = y^X_t$. For $\mu > 0$ write $\mathcal{E}_\mu$ for the g-expectation of the driver $g(t, y, z) = \mu |z|$, and $\mathcal{E}_{-\mu}$ for that of $g(t, y, z) = -\mu |z|$.

The solution exists and is unique, so $\mathcal{E}_g$ is well defined; it preserves constants, $\mathcal{E}_g[c] = c$, because $(c, 0)$ solves the equation with terminal value $c$ when $g(\cdot, y, 0) \equiv 0$.

## Depends on

- [Augmented Brownian filtration](../is-augmented-brownian-filtration.md): the filtration of the equation.
- [Solution of a one-dimensional BSDE on $[0, T]$](../is-bsdesolution.md): the solution that defines $\mathcal{E}_g$.

## Proof depends on

- [Existence and uniqueness for BSDEs with Lipschitz generators](../bsde-exists-unique.md): existence and uniqueness of $(y^X, z^X)$, so that $\mathcal{E}_g$ is well defined.
- [Constant solutions and constant preservation of g-expectations](../is-bsdesolution-const.md): $\mathcal{E}_g[c] = c$.

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 2, conditions (2.1), Definition 2.1 and the notation $\mathcal{E}_\mu$, $\mathcal{E}_{-\mu}$ before Lemma 2.2. The source allows a $d$-dimensional Brownian motion; this page states the case $d = 1$.
