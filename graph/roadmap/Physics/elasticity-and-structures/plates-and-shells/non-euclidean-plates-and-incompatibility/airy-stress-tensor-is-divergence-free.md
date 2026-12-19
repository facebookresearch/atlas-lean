# Airy stress tensor is divergence-free

This page concerns the equilibrium of stress tensors built from an Airy stress potential on a planar domain: it asks whether such a tensor, obtained from the second derivatives of a sufficiently smooth scalar function, balances internal forces without body forces.

Let $\omega \subset \mathbb{R}^2$ be an open domain with Cartesian coordinates $(x, y)$. Let $C^3(\omega; \mathbb{R})$ denote the real-valued functions on $\omega$ whose partial derivatives up to order three exist and are continuous. Subscripts denote partial derivatives, e.g. $\Phi_{xx} = \partial^2 \Phi / \partial x^2$, $\Phi_{yy} = \partial^2 \Phi / \partial y^2$, $\Phi_{xy} = \partial^2 \Phi / \partial x \partial y$, and $\partial_x = \partial / \partial x$, $\partial_y = \partial / \partial y$. For a scalar potential $\Phi$, its Airy stress tensor $\boldsymbol{\sigma}(\Phi) = \begin{pmatrix} \sigma_{xx} & \sigma_{xy} \\ \sigma_{yx} & \sigma_{yy} \end{pmatrix}$ is the symmetric $2 \times 2$ matrix-valued function on $\omega$ with

$$
\sigma_{xx} = \Phi_{yy}, \qquad \sigma_{yy} = \Phi_{xx}, \qquad \sigma_{xy} = \sigma_{yx} = -\Phi_{xy}.
$$

The divergence $\nabla \cdot \boldsymbol{\sigma}$ of a matrix-valued $\boldsymbol{\sigma}$ is the vector with components $\partial_x \sigma_{xx} + \partial_y \sigma_{xy}$ and $\partial_x \sigma_{yx} + \partial_y \sigma_{yy}$, and $\mathbf{0}$ is the zero vector of $\mathbb{R}^2$.

**Theorem.** When $\Phi \in C^3(\omega; \mathbb{R})$, equality of mixed partial derivatives gives $\partial_x \sigma_{xx} + \partial_y \sigma_{xy} = 0$ and $\partial_x \sigma_{xy} + \partial_y \sigma_{yy} = 0$, so $\nabla \cdot \boldsymbol{\sigma}(\Phi) = \mathbf{0}$ identically.

## Depends on

- [Airy stress tensor of a scalar potential](airy-stress-tensor-of-a-scalar-potential.md)

## Proof depends on

None.

## Sources

- L. D. Landau and E. M. Lifshitz, *Theory of Elasticity*, 3rd ed., Course of Theoretical Physics Vol. 7 (Butterworth-Heinemann, 1986), Section 7 and Section 14, [doi:10.1016/C2009-0-25521-8](https://doi.org/10.1016/C2009-0-25521-8).
- P. G. Ciarlet, *Mathematical Elasticity, Volume II: Theory of Plates* (North-Holland, 1997), Section 5.2, [ISBN 978-0-444-82570-4](https://www.sciencedirect.com/bookseries/studies-in-mathematics-and-its-applications/vol/27/suppl/C).
