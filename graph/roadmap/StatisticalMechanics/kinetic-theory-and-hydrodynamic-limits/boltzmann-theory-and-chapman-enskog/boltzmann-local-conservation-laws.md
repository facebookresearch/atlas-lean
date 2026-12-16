# Local conservation laws and entropy inequality of the Boltzmann equation

Testing the inhomogeneous Boltzmann equation against the five collision invariants $(1, v, \frac{1}{2}|v|^2)$ and $\log f$ produces exact local mass, momentum, and energy balance equations and the local H-theorem entropy inequality.

Let $f : [0, t_{\max}] \times \Omega \times \mathbb{R}^3 \to (0, \infty)$ be a classical solution of the spatially inhomogeneous Boltzmann equation $\partial_t f + v \cdot \nabla_x f = \varepsilon^{-1} Q(f, f)$ (with $\Omega = \mathbb{R}^3$ or $\mathbb{T}^3$, $t_{\max} > 0$, $\varepsilon > 0$, cutoff kernel $B \ge 0$ of exponent $\gamma \in [0, 1]$) satisfying the uniform moment and regularity bounds needed to differentiate under velocity integrals and apply the weak form of $Q(f, f)$ at every $(t, x)$.

**Theorem.**

1. (Local conservation laws.) The hydrodynamic moments $(\rho, u, T, P, q)$ satisfy the exact system of five macroscopic conservation laws (with total energy density $E = \frac{1}{2}\rho |u|^2 + \frac{3}{2}\rho T$):

$$
\partial_t \rho + \nabla_x \cdot (\rho u) = 0,
$$

$$
\partial_t (\rho u) + \nabla_x \cdot (\rho u \otimes u + P) = 0,
$$

$$
\partial_t E + \nabla_x \cdot (E u + P u + q) = 0.
$$

2. (Local entropy production inequality.) Defining the local $H$-functional density $\mathcal{H}(t, x) = \int_{\mathbb{R}^3} f \log f\, dv$, entropy flux $J_{\mathcal{H}}(t, x) = \int_{\mathbb{R}^3} v\, f \log f\, dv$, and nonnegative dissipation $D(f)(t, x) = -\int Q(f, f)\log f\, dv \ge 0$,

$$
\partial_t \mathcal{H} + \nabla_x \cdot J_{\mathcal{H}} = -\frac{1}{\varepsilon}\, D(f) \le 0.
$$

Integrating over $\Omega = \mathbb{T}^3$ (or $\mathbb{R}^3$ with vanishing spatial flux at infinity) yields global conservation of mass, momentum, and energy together with

$$
\frac{d}{dt} \int_\Omega \mathcal{H}\, dx = -\frac{1}{\varepsilon} \int_\Omega D(f)\, dx \le 0.
$$

## Depends on

- [Spatially inhomogeneous Boltzmann equation and hydrodynamic moments](spatially-inhomogeneous-boltzmann-equation.md): spatially inhomogeneous Boltzmann equation and hydrodynamic moments
- [Boltzmann's H-theorem for the spatially homogeneous equation](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/boltzmann-h-theorem.md): collision conservation $\int Q(f,f)\varphi\,dv = 0$ and nonnegativity $D(f) \ge 0$

## Proof depends on

- [Spatially inhomogeneous Boltzmann equation and hydrodynamic moments](spatially-inhomogeneous-boltzmann-equation.md): definitions of $\rho, u, T, P, q, E$
- [Boltzmann's H-theorem for the spatially homogeneous equation](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/boltzmann-h-theorem.md): weak-form identities for $\varphi \in \{1, v_i, |v|^2, \log f\}$

## Sources

- L. Saint-Raymond, *Hydrodynamic Limits of the Boltzmann Equation*, Lecture Notes in Mathematics 1971, Springer, 2009, Chapter 1, §1.2, Eqs. (1.11)–(1.15), [doi:10.1007/978-3-540-92847-8](https://doi.org/10.1007/978-3-540-92847-8).
- C. Villani, "A review of mathematical topics in collisional kinetic theory", in *Handbook of Mathematical Fluid Dynamics*, Vol. I, North-Holland, 2002, Chapter 1, §§2.3–2.4, [doi:10.1016/S1874-5792(02)80004-0](https://doi.org/10.1016/S1874-5792(02)80004-0).
