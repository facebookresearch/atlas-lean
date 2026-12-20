# Cable-graph Gaussian free field and cable-graph Brownian loop soup

Replacing each edge of a finite weighted graph with a continuous interval of resistance length $\rho_e = (2c_e)^{-1}$ produces its cable graph $\widetilde{G}$, supporting a continuous Gaussian free field $\tilde{\varphi}$ and a Brownian loop soup $\widetilde{\mathcal{L}}_\alpha$ with continuous local times.

Let $G = (V, E, c)$ be a finite connected simple graph with symmetric positive conductances $c_e = c_{xy} > 0$ on edges $e = \{x, y\} \in E$, nonempty boundary $\partial V \subsetneq V$, and interior $V_0 := V \setminus \partial V$.

1. **Cable (metric) graph:** The **cable graph** $\widetilde{G}$ associated to $(G, c)$ is the compact metric space obtained by gluing, for each edge $e = \{x, y\} \in E$, a real interval $I_e \cong [0, \rho_e]$ of length $\rho_e := \frac{1}{2 c_e} > 0$ between its endpoints $x$ and $y$.

2. **Cable-graph Gaussian free field:** The zero-boundary **cable-graph Gaussian free field** $(\tilde{\varphi}(u))_{u \in \widetilde{G}}$ is the continuous centered Gaussian process on $\widetilde{G}$ obtained by sampling the zero-boundary discrete GFF $(h(x))_{x \in V}$ on $V$ (with $h|_{\partial V} = 0$ and covariance $G_{V_0} = (-\Delta_G|_{V_0})^{-1}$ on $V_0$) and then, conditionally on $(h(x))_{x \in V}$, setting on each cable $I_e \cong [0, \rho_e]$ independently

$$
\tilde{\varphi}(s) := \left(1 - \frac{s}{\rho_e}\right) h(x) + \frac{s}{\rho_e}\, h(y) + \beta_e(s), \qquad s \in [0, \rho_e],
$$

where $\beta_e$ is an independent centered Gaussian bridge on $[0, \rho_e]$ pinned at $\beta_e(0) = \beta_e(\rho_e) = 0$ with covariance $\operatorname{Cov}(\beta_e(s), \beta_e(t)) = \frac{2 \min(s, t)(\rho_e - \max(s, t))}{\rho_e}$, which is the Dirichlet Green's function of $-\frac{1}{2}\frac{d^2}{ds^2}$ on $[0, \rho_e]$.

3. **Cable-graph Brownian motion and loop soup:** Let $(\tilde{B}_t)_{t \ge 0}$ be the standard continuous-time Brownian motion on $\widetilde{G}$ (standard 1D Brownian motion with generator $\frac{1}{2}\frac{d^2}{ds^2}$ inside each cable, executing uniform excursions at vertices) killed upon hitting $\partial V$, with jointly continuous local-time density $(\tilde{L}_t^u)_{u \in \widetilde{G}}$. The **cable-graph Brownian loop soup** $\widetilde{\mathcal{L}}_\alpha$ of intensity parameter $\alpha > 0$ (corresponding to central charge $c = 2\alpha$) is the Poisson point process of unrooted continuous Brownian loops in $\widetilde{G} \setminus \partial V$ with intensity $\alpha\,\tilde{\mu}_{\widetilde{G} \setminus \partial V}^{\mathrm{loop}}$, where $\tilde{\mu}_{\widetilde{G} \setminus \partial V}^{\mathrm{loop}} = \int_{\widetilde{G}} \int_0^\infty \frac{1}{t}\, \tilde{p}_t(u, u)\, \tilde{\mathbb{P}}^t_{u,u}\, dt\, du$ (pushed forward to unrooted loops), $\tilde{p}_t$ being the transition density of the killed $\tilde{B}$ with respect to length measure $du$ and $\tilde{\mathbb{P}}^t_{u,u}$ its bridge law, and its total **occupation-time field** is $\tilde{L}_u(\widetilde{\mathcal{L}}_\alpha) := \sum_{\gamma \in \widetilde{\mathcal{L}}_\alpha} \tilde{L}^u(\gamma)$ for $u \in \widetilde{G}$.

## Depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](../gaussian-free-field/discrete-gaussian-free-field.md)
- [Brownian loop measure and Brownian loop soup](brownian-loop-measure-and-loop-soup.md)
- [Existence of Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Proof depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](../gaussian-free-field/discrete-gaussian-free-field.md)
- [Brownian loop measure and Brownian loop soup](brownian-loop-measure-and-loop-soup.md)
- [Existence of Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Sources

- T. Lupu, *From loop clusters and random interlacements to the free field*, Ann. Probab. 44 (2016), 2117–2146, [Project Euclid](https://doi.org/10.1214/15-AOP1019), Section 2.
- W. Werner and E. Powell, *Lecture Notes on the Gaussian Free Field*, Cours Spécialisés 28, Société Mathématique de France (2021), [SMF](https://smf.emath.fr/publications/lecture-notes-gaussian-free-field), Chapter 2.
