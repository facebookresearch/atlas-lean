# Navier–Cauchy equation of linear isotropic elastodynamics

Combining linearized strain, the isotropic Hooke law with Lamé constants $\lambda, \mu$, and Cauchy's momentum balance yields the Navier–Cauchy hyperbolic partial differential equation for the three-dimensional elastic displacement $\mathbf{u}$.

Let $\Omega \subseteq \mathbb{R}^3$ be an open elastic domain and $J \subseteq \mathbb{R}$ an open time interval. Let $\rho > 0$ be a constant mass density and let $\lambda, \mu \in \mathbb{R}$ be constant **Lamé moduli** satisfying the positive-definite strain-energy conditions $\mu > 0$ and $3\lambda + 2\mu > 0$ (equivalently positive shear modulus $\mu > 0$ and positive bulk modulus $K = \lambda + \frac{2}{3}\mu > 0$, which implies $\lambda + 2\mu = K + \frac{4}{3}\mu > 0$). For a $C^2$ displacement field $\mathbf{u} : \Omega\times J \to \mathbb{R}^3$, define the linearized symmetric strain tensor and isotropic Cauchy stress tensor by

$$
\boldsymbol{\varepsilon}(\mathbf{u}) = \frac{1}{2}\big(\nabla\mathbf{u} + (\nabla\mathbf{u})^\mathsf{T}\big), \qquad \boldsymbol{\sigma}(\mathbf{u}) = \lambda(\nabla\cdot\mathbf{u})I_3 + 2\mu\,\boldsymbol{\varepsilon}(\mathbf{u}).
$$

Given a body-force density $\mathbf{f} : \Omega\times J \to \mathbb{R}^3$, Cauchy's momentum balance $\rho\ddot{\mathbf{u}} = \nabla\cdot\boldsymbol{\sigma} + \mathbf{f}$ is the **Navier–Cauchy equation of isotropic linear elastodynamics**:

$$
\rho\frac{\partial^2\mathbf{u}}{\partial t^2} = (\lambda + \mu)\nabla(\nabla\cdot\mathbf{u}) + \mu\Delta\mathbf{u} + \mathbf{f},
$$

or equivalently, using the vector Laplacian curl–div identity,

$$
\rho\frac{\partial^2\mathbf{u}}{\partial t^2} = (\lambda + 2\mu)\nabla(\nabla\cdot\mathbf{u}) - \mu\nabla\times(\nabla\times\mathbf{u}) + \mathbf{f}.
$$

## Context

Governing partial differential equation of linear elastic wave propagation in homogeneous isotropic solids, unifying compressional and shear wave dynamics.

## Depends on

- [Bulk and shear moduli from Young's modulus and Poisson's ratio](../isotropic-elastic-energy/bulk-and-shear-moduli-from-young-s-modulus-and-poisson-s-ratio.md)
- [Existence and uniqueness of weak solutions in linear elastostatics](existence-and-uniqueness-of-weak-solutions-in-linear-elastostatics.md)

## Proof depends on

None.

## Expansion

Using equality of mixed second partials for $\mathbf{u} \in C^2$,

$$
(\nabla\cdot\boldsymbol{\sigma})_i = \sum_{j=1}^3 \partial_j\big(\lambda(\nabla\cdot\mathbf{u})\delta_{ij} + \mu(\partial_j u_i + \partial_i u_j)\big) = (\lambda + \mu)\partial_i(\nabla\cdot\mathbf{u}) + \mu\Delta u_i.
$$

Applying the standard vector Laplacian identity $\Delta u = \nabla(\nabla\cdot u) - \nabla\times(\nabla\times u)$ yields the curl–divergence form.

## Sources

- J. D. Achenbach, *Wave Propagation in Elastic Solids* (North-Holland, 1973), Chapter 2, Sections 2.3–2.5, [ScienceDirect](https://doi.org/10.1016/B978-0-7204-0325-1.X5001-2).
- L. D. Landau and E. M. Lifshitz, *Theory of Elasticity*, 3rd ed. (Pergamon Press, 1986), Section 22, pp. 87–90.
