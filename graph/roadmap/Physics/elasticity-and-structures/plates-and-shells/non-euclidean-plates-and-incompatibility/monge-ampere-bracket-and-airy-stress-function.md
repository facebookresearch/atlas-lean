# Monge–Ampère bracket and Airy stress potential

The Monge–Ampère bracket is a symmetric bilinear differential operator on planar $C^2$ functions whose diagonal recovers the Hessian determinant, and the Airy stress potential represents divergence-free symmetric two-dimensional stress tensors via rotated second derivatives.

**Definition.** Let $\omega \subset \mathbb{R}^2$ be an open domain with Cartesian coordinates $(x, y)$.

**1. (Monge–Ampère bracket.)** For $u, v \in C^2(\omega; \mathbb{R})$, define the symmetric bilinear **Monge–Ampère bracket** $[u, v] \colon \omega \to \mathbb{R}$ by

$$
[u, v] = u_{xx} v_{yy} + u_{yy} v_{xx} - 2 u_{xy} v_{xy}.
$$

In particular, $\frac{1}{2}[w, w] = w_{xx} w_{yy} - w_{xy}^2 = \det D^2 w$ is the Hessian determinant of $w$.

**2. (Airy stress potential.)** Given a scalar potential $\Phi \in C^2(\omega; \mathbb{R})$, the associated symmetric two-dimensional **Airy stress tensor** $\boldsymbol{\sigma}(\Phi) \colon \omega \to \operatorname{Sym}_2(\mathbb{R})$ is defined by

$$
\sigma_{xx} = \Phi_{yy}, \qquad \sigma_{yy} = \Phi_{xx}, \qquad \sigma_{xy} = \sigma_{yx} = -\Phi_{xy},
$$

equivalently $\boldsymbol{\sigma}(\Phi) = \operatorname{cof}(D^2 \Phi)$. When $\Phi \in C^3(\omega; \mathbb{R})$, equality of mixed partial derivatives gives $\partial_x \sigma_{xx} + \partial_y \sigma_{xy} = 0$ and $\partial_x \sigma_{xy} + \partial_y \sigma_{yy} = 0$, so $\nabla \cdot \boldsymbol{\sigma}(\Phi) = \mathbf{0}$ identically.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. D. Landau and E. M. Lifshitz, *Theory of Elasticity*, 3rd ed., Course of Theoretical Physics Vol. 7 (Butterworth-Heinemann, 1986), Section 7 and Section 14, [doi:10.1016/C2009-0-25521-8](https://doi.org/10.1016/C2009-0-25521-8).
- P. G. Ciarlet, *Mathematical Elasticity, Volume II: Theory of Plates* (North-Holland, 1997), Section 5.2, [ISBN 978-0-444-82570-4](https://www.sciencedirect.com/bookseries/studies-in-mathematics-and-its-applications/vol/27/suppl/C).
