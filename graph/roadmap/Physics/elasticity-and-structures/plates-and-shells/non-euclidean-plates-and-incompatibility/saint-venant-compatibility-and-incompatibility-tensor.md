# Saint-Venant compatibility and the linearized incompatibility tensor

On a simply connected three-dimensional domain, a $C^2$ symmetric strain field equals the symmetric gradient of a displacement field if and only if its double-curl incompatibility tensor vanishes identically.

**Theorem (Saint-Venant).** Let $\Omega \subset \mathbb{R}^3$ be a connected, simply connected open set and let $\boldsymbol{\varepsilon} \in C^2(\Omega; \operatorname{Sym}_3(\mathbb{R}))$ be a twice continuously differentiable symmetric matrix field. Define the **Saint-Venant incompatibility tensor** $\operatorname{inc}(\boldsymbol{\varepsilon}) \in C^0(\Omega; \operatorname{Sym}_3(\mathbb{R}))$ in Cartesian indices by

$$
\bigl(\operatorname{inc}(\boldsymbol{\varepsilon})\bigr)_{ij} = \epsilon_{ikl}\,\epsilon_{jmn}\,\partial_k \partial_m \varepsilon_{ln},
$$

where $\epsilon_{ikl}$ is the Levi-Civita permutation symbol and repeated indices are summed over $\{1, 2, 3\}$ (equivalently $\operatorname{inc}(\boldsymbol{\varepsilon}) = \nabla \times (\nabla \times \boldsymbol{\varepsilon})^{\mathsf{T}}$). Then there exists a displacement field $\mathbf{u} \in C^3(\Omega; \mathbb{R}^3)$ satisfying

$$
\boldsymbol{\varepsilon} = \frac{1}{2}\bigl(\nabla \mathbf{u} + (\nabla \mathbf{u})^{\mathsf{T}}\bigr) \quad \text{on } \Omega
$$

if and only if $\operatorname{inc}(\boldsymbol{\varepsilon}) = \mathbf{0}$ throughout $\Omega$. When $\operatorname{inc}(\boldsymbol{\varepsilon}) = \mathbf{0}$, the displacement field $\mathbf{u}$ is unique up to an infinitesimal rigid motion $\mathbf{u}_0 + \boldsymbol{\omega} \times \mathbf{x}$ with constant $\mathbf{u}_0, \boldsymbol{\omega} \in \mathbb{R}^3$.

In two dimensions on a simply connected open domain $\omega \subset \mathbb{R}^2$, the operator reduces to the scalar compatibility condition

$$
\operatorname{curl}\operatorname{curl}(\boldsymbol{\varepsilon}) = \partial_2^2 \varepsilon_{11} + \partial_1^2 \varepsilon_{22} - 2\partial_1 \partial_2 \varepsilon_{12} = 0.
$$

## Depends on

- [Navier–Cauchy equation of linear isotropic elastodynamics](../../linear-elastostatics/navier-cauchy-equation-of-isotropic-elastodynamics.md)

## Proof depends on

- [Poincaré lemma on Euclidean space](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/poincare-lemma-euclidean.md)
- [Local primitives of closed forms](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/local-primitives-of-closed-forms.md)

## Sources

- P. G. Ciarlet, *An Introduction to Differential Geometry with Applications to Elasticity* (Springer, 2005), Chapter 3, Theorem 3.2-1, [doi:10.1007/1-4020-4248-5](https://doi.org/10.1007/1-4020-4248-5).
- M. E. Gurtin, *The Linear Theory of Elasticity*, in *Handbuch der Physik* Vol. VIa/2 (Springer, 1972), Section 14, [doi:10.1007/978-3-662-39776-3_1](https://doi.org/10.1007/978-3-662-39776-3_1).
