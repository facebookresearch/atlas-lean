# Exact avalanche-size distribution of the Brownian Force Model

In the Brownian Force Model with confining mass $m > 0$ and force diffusivity $\sigma > 0$, the total avalanche size $S$ following a drive step $w_0 = |\Lambda| \delta w > 0$ follows an exact inverse Gaussian law whose small-step density is $\rho(S) = (2\sqrt{\pi S_m})^{-1} S^{-3/2} e^{-S/(4S_m)}$ with $S_m = \sigma / m^4$.

Consider the Brownian Force Model on a finite lattice $\Lambda$ ($d = 0$ being a single particle $|\Lambda| = 1$) with confining curvature $m > 0$, Brownian force increment variance $\mathbb{E}[(F(x, u) - F(x, u'))^2] = 2 \sigma |u - u'|$ ($\sigma > 0$), and characteristic avalanche scale

$$
S_m := \frac{\sigma}{m^4} > 0.
$$

Start at a quasi-static pinned state at position $w$ and advance the parabolic well uniformly by $\delta w > 0$, with total driving increment $w_0 := |\Lambda|\, \delta w > 0$.

**Theorem (Le Doussal–Wiese, 2009, 2013; ABBM / BFM exact avalanche law).**

1. (Exact finite-step inverse Gaussian law.) For every $w_0 > 0$, the total avalanche size $S$ has the exact inverse Gaussian density on $(0, \infty)$:

$$
p_{w_0}(S) = \frac{m^2 w_0}{\sqrt{4 \pi \sigma S^3}} \exp\biggl(-\frac{(m^2 S - m^2 w_0)^2}{4 \sigma S}\biggr) = \frac{w_0}{2\sqrt{\pi S_m}\, S^{3/2}} \exp\biggl(-\frac{(S - w_0)^2}{4 S_m S}\biggr), \qquad S > 0,
$$

with exact mean $\mathbb{E}[S] = w_0$ and variance $\operatorname{Var}(S) = 2 S_m w_0$.

2. (Exact Lévy density and universal exponent $\tau = 3/2$.) In the single-avalanche limit $w_0 \downarrow 0$, the avalanche-size density per unit driving increment $\rho(S) := \lim_{w_0 \downarrow 0} p_{w_0}(S) / w_0$ is

$$
\rho(S) = \frac{1}{2\sqrt{\pi S_m}}\, S^{-3/2} \exp\biggl(-\frac{S}{4 S_m}\biggr), \qquad S > 0,
$$

which satisfies the normalization and moment identities $\int_0^\infty S\,\rho(S)\, dS = 1$ and $\int_0^\infty S^2\,\rho(S)\, dS = 2 S_m$ (so $S_m = \mathbb{E}[S^2] / (2\,\mathbb{E}[S])$), and exhibits the universal mean-field power-law avalanche exponent $\tau = 3/2$ for $S \ll S_m$.

3. (Exact Laplace exponent.) For every $\mu \ge 0$, the Lévy–Khintchine Laplace exponent $Z(\mu) := \int_0^\infty (1 - e^{-\mu S})\, \rho(S)\, dS$ is given in closed form by

$$
Z(\mu) = \int_0^\infty \bigl(1 - e^{-\mu S}\bigr)\,\rho(S)\, dS = \frac{\sqrt{1 + 4 S_m \mu} - 1}{2 S_m},
\qquad
\text{satisfying}
\qquad
Z(\mu) + S_m Z(\mu)^2 = \mu
$$

and $\mathbb{E}[e^{-\mu S}] = \exp(-w_0 Z(\mu))$ for every $w_0 > 0$ and $\mu \ge 0$.

*Proof idea.* For $d = 0$ (single particle, Le Doussal–Wiese 2009), the residual force $X(s) := m^2 w_0 + F(u + s) - F(u) - m^2 s$ is a Brownian motion with variance $2 \sigma s$ and drift $-m^2 s$, whose first hitting time of $0$ is $S$ and has the exact inverse Gaussian density $p_{w_0}(S)$. For spatially extended interfaces $d \ge 1$ (Le Doussal–Wiese 2013), summing the velocity SDE over $x \in \Lambda$ eliminates the conservative elastic term $\sum_{x \in \Lambda} (\Delta v)_x = 0$, reducing the center-of-mass velocity $V(t) = \sum_{x \in \Lambda} v_x(t)$ identically to the $d = 0$ ABBM Feller diffusion with driving increment $w_0 = |\Lambda|\, \delta w$, so $S = \int V(t)\, dt$ obeys the identical inverse Gaussian distribution.

## Depends on

- [Brownian Force Model of elastic interface depinning](brownian-force-model-of-depinning.md): Brownian Force Model definition, velocity SDE, parameters $m, \sigma$, and avalanche size $S$

## Proof depends on

- [Brownian Force Model of elastic interface depinning](brownian-force-model-of-depinning.md): center-of-mass reduction of the velocity SDE to the $d = 0$ ABBM first-passage time of drifted Brownian motion

## Sources

- P. Le Doussal and K. J. Wiese, "Driven particle in a random landscape: Disorder correlator, avalanche distribution, and extreme value statistics of records", *Physical Review E* 79 (2009), 051105, §III, Eqs. (35)–(47), [doi:10.1103/PhysRevE.79.051105](https://doi.org/10.1103/PhysRevE.79.051105).
- P. Le Doussal and K. J. Wiese, "Avalanche dynamics of elastic interfaces", *Physical Review E* 88 (2013), 022106, §III, [doi:10.1103/PhysRevE.88.022106](https://doi.org/10.1103/PhysRevE.88.022106).
- K. J. Wiese, "Theory and experiments for disordered elastic manifolds, depinning, avalanches, and sandpiles", *Reports on Progress in Physics* 85 (2022), 086502, §4.2, Eqs. (4.10)–(4.18), [doi:10.1088/1361-6633/ac4648](https://doi.org/10.1088/1361-6633/ac4648).
