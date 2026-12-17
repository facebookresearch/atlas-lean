# Biot–Savart law for velocity recovery from vorticity in three dimensions

In three-dimensional unbounded incompressible flow, a smooth compactly supported divergence-free vorticity field $\boldsymbol{\omega}$ uniquely determines the vanishing-at-infinity velocity field $\mathbf{u}$ through the Biot–Savart convolution integral.

**Theorem.** Let $\boldsymbol{\omega} \in C_c^1(\mathbb{R}^3; \mathbb{R}^3)$ be a compactly supported continuously differentiable vector field satisfying $\nabla\cdot\boldsymbol{\omega} = 0$ on $\mathbb{R}^3$. Define the **Biot–Savart velocity field** $\mathbf{u} : \mathbb{R}^3 \to \mathbb{R}^3$ by

$$
\mathbf{u}(\mathbf{x}) = \frac{1}{4\pi}\int_{\mathbb{R}^3} \frac{\boldsymbol{\omega}(\mathbf{y}) \times (\mathbf{x} - \mathbf{y})}{|\mathbf{x} - \mathbf{y}|^3}\,d^3 y.
$$

Then:

**1. Vector potential and PDE recovery.** The integral converges absolutely for every $\mathbf{x} \in \mathbb{R}^3$, equals $\nabla\times\mathbf{A}(\mathbf{x})$ for the Newtonian vector potential $\mathbf{A} = (4\pi|\cdot|)^{-1} * \boldsymbol{\omega}$, and satisfies $\mathbf{u} \in C^1(\mathbb{R}^3;\mathbb{R}^3)$, $\nabla\cdot\mathbf{u} = 0$, $\nabla\times\mathbf{u} = \boldsymbol{\omega}$ on $\mathbb{R}^3$, and $|\mathbf{u}(\mathbf{x})| = O(|\mathbf{x}|^{-2})$ as $|\mathbf{x}| \to \infty$.

**2. Uniqueness.** If $\tilde{\mathbf{u}} \in C^1(\mathbb{R}^3;\mathbb{R}^3)$ also satisfies $\nabla\cdot\tilde{\mathbf{u}} = 0$, $\nabla\times\tilde{\mathbf{u}} = \boldsymbol{\omega}$, and $\tilde{\mathbf{u}}(\mathbf{x}) \to \mathbf{0}$ as $|\mathbf{x}| \to \infty$, then $\tilde{\mathbf{u}} = \mathbf{u}$ identically on $\mathbb{R}^3$.

## Context

Inverts the curl operator for three-dimensional incompressible fluid mechanics, closing the vorticity formulation of the Euler and Navier–Stokes equations; mathematically identical to the magnetostatic Biot–Savart law with $\boldsymbol{\omega}$ replacing $\mu_0\mathbf{J}$.

## Depends on

- [The vorticity equation of an ideal incompressible fluid](vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [The Biot–Savart law from the vector potential of a steady current](../../../fields-electromagnetism/magnetostatics-and-induction/biot-savart-law.md)

## Proof depends on

- [The Biot–Savart law from the vector potential of a steady current](../../../fields-electromagnetism/magnetostatics-and-induction/biot-savart-law.md)

## Expansion

Set $\mathbf{A} = G * \boldsymbol{\omega}$ where $G(\mathbf{z}) = (4\pi|\mathbf{z}|)^{-1}$ solves $-\Delta G = \delta_0$. Because $\nabla\cdot\boldsymbol{\omega} = 0$ and $\boldsymbol{\omega}$ has compact support, integration by parts gives $\nabla\cdot\mathbf{A} = G * (\nabla\cdot\boldsymbol{\omega}) = 0$. Therefore $\mathbf{u} = \nabla\times\mathbf{A}$ obeys $\nabla\cdot\mathbf{u} = 0$ and $\nabla\times\mathbf{u} = -\Delta\mathbf{A} = \boldsymbol{\omega}$. For uniqueness, $\mathbf{w} = \tilde{\mathbf{u}} - \mathbf{u}$ is divergence-free and curl-free, hence each component is harmonic and vanishes at infinity, so $\mathbf{w} \equiv \mathbf{0}$ by Liouville's theorem.

## Sources

- A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow* (Cambridge University Press, 2002), Section 2.4, Proposition 2.16, pp. 71–73, [doi.org](https://doi.org/10.1017/CBO9780511613203).
- G. K. Batchelor, *An Introduction to Fluid Dynamics* (Cambridge University Press, 1967), Section 2.4, pp. 86–88, [Cambridge Core](https://doi.org/10.1017/CBO9780511800955).
