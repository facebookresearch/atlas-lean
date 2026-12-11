# Airy stress tensor of a scalar potential

This page introduces the Airy stress potential. It builds a symmetric two-dimensional stress tensor on a planar domain from one scalar function through that function's second derivatives.

**Definition.** Let $\omega \subset \mathbb{R}^2$ be an open domain with Cartesian coordinates $(x, y)$. Let $C^2(\omega; \mathbb{R})$ denote the real-valued functions on $\omega$ whose partial derivatives up to order two exist and are continuous. Subscripts denote partial derivatives, e.g. $\Phi_{xx} = \partial^2 \Phi / \partial x^2$, $\Phi_{yy} = \partial^2 \Phi / \partial y^2$, $\Phi_{xy} = \partial^2 \Phi / \partial x \partial y$. The space of real symmetric $2 \times 2$ matrices is $\operatorname{Sym}_2(\mathbb{R})$. The Hessian matrix of $\Phi$ is $D^2 \Phi = \begin{pmatrix} \Phi_{xx} & \Phi_{xy} \\ \Phi_{xy} & \Phi_{yy} \end{pmatrix}$. For a $2 \times 2$ matrix $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$, its cofactor matrix is $\operatorname{cof}(A) = \begin{pmatrix} d & -c \\ -b & a \end{pmatrix}$. A matrix-valued $\boldsymbol{\sigma}$ is written $\boldsymbol{\sigma} = \begin{pmatrix} \sigma_{xx} & \sigma_{xy} \\ \sigma_{yx} & \sigma_{yy} \end{pmatrix}$. Given a scalar potential $\Phi \in C^2(\omega; \mathbb{R})$, the associated symmetric two-dimensional **Airy stress tensor** $\boldsymbol{\sigma}(\Phi) \colon \omega \to \operatorname{Sym}_2(\mathbb{R})$ is defined by

$$
\sigma_{xx} = \Phi_{yy}, \qquad \sigma_{yy} = \Phi_{xx}, \qquad \sigma_{xy} = \sigma_{yx} = -\Phi_{xy},
$$

equivalently $\boldsymbol{\sigma}(\Phi) = \operatorname{cof}(D^2 \Phi)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. D. Landau and E. M. Lifshitz, *Theory of Elasticity*, 3rd ed., Course of Theoretical Physics Vol. 7 (Butterworth-Heinemann, 1986), Section 7 and Section 14, [doi:10.1016/C2009-0-25521-8](https://doi.org/10.1016/C2009-0-25521-8).
- P. G. Ciarlet, *Mathematical Elasticity, Volume II: Theory of Plates* (North-Holland, 1997), Section 5.2, [ISBN 978-0-444-82570-4](https://www.sciencedirect.com/bookseries/studies-in-mathematics-and-its-applications/vol/27/suppl/C).
