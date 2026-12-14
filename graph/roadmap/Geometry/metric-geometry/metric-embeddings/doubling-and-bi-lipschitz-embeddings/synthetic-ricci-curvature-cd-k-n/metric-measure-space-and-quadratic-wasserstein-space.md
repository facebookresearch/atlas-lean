# Metric measure space and quadratic Wasserstein geodesics

A metric measure space $(X, d, \mathfrak{m})$ consists of a complete separable metric space equipped with a locally finite Borel measure. The quadratic Wasserstein space $(\mathcal{P}_2(X), W_2)$ metrizes probability measures of finite second moment via optimal quadratic transport cost, and its constant-speed geodesics lift to dynamical optimal transport plans.

Let $(X, d)$ be a complete separable (Polish) metric space and let $\mathfrak{m}$ be a nonnegative Borel measure on $X$ that is finite on bounded sets and nonzero (a **metric measure space** $(X, d, \mathfrak{m})$).

**Quadratic Wasserstein space.** Let $\mathcal{P}_2(X)$ be the set of Borel probability measures $\mu$ on $X$ with $\int_X d(x, x_0)^2\,d\mu(x) < \infty$ for some (equivalently all) $x_0 \in X$. The **quadratic Wasserstein distance** $W_2(\mu_0, \mu_1)$ between $\mu_0, \mu_1 \in \mathcal{P}_2(X)$ is

$$W_2(\mu_0, \mu_1) = \left(\inf_{\pi \in \Pi(\mu_0, \mu_1)} \int_{X \times X} d(x, y)^2\,d\pi(x, y)\right)^{1/2},$$

where $\Pi(\mu_0, \mu_1)$ is the set of Borel probability couplings on $X \times X$ with marginals $\mu_0$ and $\mu_1$.

**Optimal dynamical plans.** The space $(\mathcal{P}_2(X), W_2)$ is complete and separable. When $(X, d)$ is a Polish geodesic space, a probability measure $\boldsymbol{\pi} \in \mathcal{P}(\operatorname{Geo}(X))$ on constant-speed minimizing geodesics is an **optimal dynamical plan** if $(e_0, e_1)_* \boldsymbol{\pi}$ is $W_2$-optimal; by Lisini's superposition theorem, every constant-speed $W_2$-geodesic $(\mu_t)_{t \in [0, 1]}$ arises as $\mu_t = (e_t)_* \boldsymbol{\pi}$ for some optimal dynamical plan $\boldsymbol{\pi}$.

## Depends on

- [Geodesic metric space](../../../geodesics-in-metric-spaces/is-geodesic-space.md)
- [Length space](../../../geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/is-length-space.md)

## Proof depends on

- [Geodesic metric space](../../../geodesics-in-metric-spaces/is-geodesic-space.md)

## Sources

- C. Villani, [*Optimal Transport: Old and New*](https://doi.org/10.1007/978-3-540-71050-9), Springer Grundlehren 338, 2009, Chs. 6–7, Theorem 6.18 and Theorem 7.21.
- S. Lisini, [*Characterization of absolutely continuous curves in Wasserstein spaces*](https://doi.org/10.1007/s00526-006-0032-2), Calc. Var. Partial Differential Equations 28 (2007), 85–120, Theorem 5.
- K.-T. Sturm, [*On the geometry of metric measure spaces. I*](https://doi.org/10.1007/s11511-006-0002-8), Acta Math. 196 (2006), 65–131, §2.
