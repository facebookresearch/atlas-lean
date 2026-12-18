# Distributional solutions of the continuity equation

A weakly continuous curve of probability measures $(\rho_t)_{t \in [0,1]}$ and a Borel velocity field $v_t$ solve the continuity equation $\partial_t \rho_t + \nabla \cdot (\rho_t v_t) = 0$ in the distributional sense if mass is conserved against every compactly supported smooth test function, forming the kinematic constraint of dynamic optimal transport.

Let $d \ge 1$. Let $(\rho_t)_{t \in [0, 1]} \subset \mathcal{P}(\mathbb{R}^d)$ be a narrowly continuous curve of Borel probability measures and let $v : (0, 1) \times \mathbb{R}^d \to \mathbb{R}^d$ be a Borel vector field satisfying the local integrability condition

$$
\int_0^1 \int_{\mathbb{R}^d} |v_t(x)|\, d\rho_t(x)\, dt < \infty.
$$

The pair $(\rho_t, v_t)$ (equivalently, the density-momentum measure pair $(\rho_t, m_t)$ with vector measure $m_t := v_t \rho_t$) is a **distributional solution of the continuity equation**

$$
\partial_t \rho_t + \nabla \cdot (\rho_t v_t) = 0 \qquad \text{on } (0, 1) \times \mathbb{R}^d
$$

if for every smooth compactly supported test function $\varphi \in C_c^\infty((0, 1) \times \mathbb{R}^d)$,

$$
\int_0^1 \int_{\mathbb{R}^d} \bigl(\partial_t \varphi(t, x) + \nabla_x \varphi(t, x) \cdot v_t(x)\bigr)\, d\rho_t(x)\, dt = 0.
$$

Equivalently, for every $\psi \in C_c^\infty(\mathbb{R}^d)$, the function $t \mapsto \int_{\mathbb{R}^d} \psi\, d\rho_t$ is absolutely continuous on $[0, 1]$ with derivative $\frac{d}{dt}\int \psi\, d\rho_t = \int \nabla \psi \cdot v_t\, d\rho_t$ for a.e. $t \in (0, 1)$.

## Depends on

- [Wasserstein distance of order $p$](../wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

None.

## Sources

- L. Ambrosio, N. Gigli, and G. Savaré, [*Gradient Flows in Metric Spaces and in the Space of Probability Measures*](https://doi.org/10.1007/978-3-7643-8722-8), 2nd ed., Birkhäuser, 2008: Chapter 8, Section 8.1.
- F. Santambrogio, [*Optimal Transport for Applied Mathematicians*](https://doi.org/10.1007/978-3-319-20828-2), Birkhäuser, 2015: Section 4.1.2.
