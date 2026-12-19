# Monge–Ampère bracket

This page introduces the Monge–Ampère bracket. It is a bilinear second-order differential operator on pairs of twice continuously differentiable functions on a planar domain, of the kind used in the equations for large deflections of thin plates.

**Definition.** Let $\omega \subset \mathbb{R}^2$ be an open domain with Cartesian coordinates $(x, y)$. Let $C^2(\omega; \mathbb{R})$ denote the real-valued functions on $\omega$ whose partial derivatives up to order two exist and are continuous. Subscripts denote partial derivatives, e.g. $u_{xx} = \partial^2 u / \partial x^2$, $u_{yy} = \partial^2 u / \partial y^2$, $u_{xy} = \partial^2 u / \partial x \partial y$. The matrix $D^2 w = \begin{pmatrix} w_{xx} & w_{xy} \\ w_{xy} & w_{yy} \end{pmatrix}$ is the Hessian matrix of $w$. For $u, v \in C^2(\omega; \mathbb{R})$, define the symmetric bilinear **Monge–Ampère bracket** $[u, v] \colon \omega \to \mathbb{R}$ by

$$
[u, v] = u_{xx} v_{yy} + u_{yy} v_{xx} - 2 u_{xy} v_{xy}.
$$

In particular, for $w \in C^2(\omega; \mathbb{R})$, $\frac{1}{2}[w, w] = w_{xx} w_{yy} - w_{xy}^2 = \det D^2 w$ is the Hessian determinant of $w$.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. D. Landau and E. M. Lifshitz, *Theory of Elasticity*, 3rd ed., Course of Theoretical Physics Vol. 7 (Butterworth-Heinemann, 1986), Section 14, [doi:10.1016/C2009-0-25521-8](https://doi.org/10.1016/C2009-0-25521-8).
- P. G. Ciarlet, *Mathematical Elasticity, Volume II: Theory of Plates* (North-Holland, 1997), Section 5.2, [ISBN 978-0-444-82570-4](https://www.sciencedirect.com/bookseries/studies-in-mathematics-and-its-applications/vol/27/suppl/C).
