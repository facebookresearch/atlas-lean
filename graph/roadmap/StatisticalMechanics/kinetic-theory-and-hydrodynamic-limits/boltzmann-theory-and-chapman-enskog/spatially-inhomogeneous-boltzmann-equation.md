# Spatially inhomogeneous Boltzmann equation and hydrodynamic moments

For a one-particle phase-space density $f(t, x, v) \ge 0$ on $[0, t_{\max}] \times \Omega \times \mathbb{R}^3$ at Knudsen number $\varepsilon > 0$, the inhomogeneous Boltzmann equation $\partial_t f + v \cdot \nabla_x f = \varepsilon^{-1} Q(f, f)$ couples free transport to elastic collisions.

Let $\Omega \subset \mathbb{R}^3$ be the spatial domain ($\mathbb{R}^3$ or periodic torus $\mathbb{T}^3$), fix time horizon $t_{\max} > 0$ and Knudsen number $\varepsilon > 0$ (ratio of mean free path to macroscopic length scale), and let $Q(f, f)$ be the elastic Boltzmann collision operator acting on the velocity variable $v \in \mathbb{R}^3$ with nonnegative cutoff kernel $B(|v - v_*|, \cos\theta)$.

The *spatially inhomogeneous Boltzmann equation* for a nonnegative phase-space density $f : [0, t_{\max}] \times \Omega \times \mathbb{R}^3 \to [0, \infty)$ is

$$
\partial_t f(t, x, v) + v \cdot \nabla_x f(t, x, v) = \frac{1}{\varepsilon}\, Q(f, f)(t, x, v).
$$

Whenever $(1 + |v|^3) f(t, x, \cdot) \in L^1(\mathbb{R}^3)$ with positive mass density $\rho(t, x) > 0$, the local *hydrodynamic moments* (mass density $\rho$, bulk velocity $u \in \mathbb{R}^3$, specific internal energy $e = \frac{3}{2} T$, temperature $T > 0$ in units $m = k_B = 1$, pressure tensor $P$, and heat flux vector $q$) are defined by

$$
\rho = \int_{\mathbb{R}^3} f\, dv,
\qquad
\rho u = \int_{\mathbb{R}^3} v\, f\, dv,
\qquad
\rho e = \frac{3}{2}\, \rho T = \frac{1}{2} \int_{\mathbb{R}^3} |v - u|^2\, f\, dv,
$$

$$
P_{ij} = \int_{\mathbb{R}^3} (v_i - u_i)(v_j - u_j)\, f\, dv,
\qquad
q = \frac{1}{2} \int_{\mathbb{R}^3} |v - u|^2 (v - u)\, f\, dv.
$$

The associated *local Maxwellian* with parameters $(\rho, u, T)$ is

$$
\mathcal{M}_{\rho, u, T}(v) = \rho\, (2\pi T)^{-3/2} \exp\Big(-\frac{|v - u|^2}{2T}\Big),
$$

which satisfies $Q(\mathcal{M}_{\rho,u,T}, \mathcal{M}_{\rho,u,T}) = 0$ pointwise in $(t, x)$.

## Depends on

- [Elastic Boltzmann collision operator](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/elastic-boltzmann-collision-operator.md): elastic Boltzmann collision operator $Q(f, f)$

## Proof depends on

- [Elastic Boltzmann collision operator](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/elastic-boltzmann-collision-operator.md): velocity-space domain and cutoff integrability of $Q(f, f)$

## Sources

- C. Villani, "A review of mathematical topics in collisional kinetic theory", in *Handbook of Mathematical Fluid Dynamics*, Vol. I, North-Holland, 2002, Chapter 1, §2, [doi:10.1016/S1874-5792(02)80004-0](https://doi.org/10.1016/S1874-5792(02)80004-0).
- L. Saint-Raymond, *Hydrodynamic Limits of the Boltzmann Equation*, Lecture Notes in Mathematics 1971, Springer, 2009, Chapter 1, §1.1, [doi:10.1007/978-3-540-92847-8](https://doi.org/10.1007/978-3-540-92847-8).
