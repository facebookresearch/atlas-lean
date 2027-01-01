# The Hodge Laplacian of smooth and distributional forms in coordinates

Let $(M,g)$ be a compact oriented smooth Riemannian manifold of dimension $n\ge1$ without boundary, let $0\le k\le n$, and let $W\subseteq M$ be the domain of a chart onto an open set $U\subseteq\mathbb R^n$, with coordinates $x_1,\dots,x_n$. Write $g^{ij}$ for the dual metric, $|g|$ for the determinant of the metric, $dx^I$ for the basis $k$-forms with $I$ increasing, and $G^{IJ}=\langle dx^I,dx^J\rangle_g$.

1. There are linear differential operators $B_{IK}$ of order at most one on $U$, with smooth real coefficients, such that every smooth $k$-form $\omega=\sum_I\omega_I\,dx^I$ on $W$ has

$$
(\Delta_H\omega)_I=-\sum_{i,j}g^{ij}\partial_i\partial_j\omega_I+\sum_KB_{IK}\omega_K .
$$

2. For every [distributional $k$-form](distributional-forms-on-a-closed-riemannian-manifold.md) $\omega$ on $M$ there are unique $\omega_I\in\mathcal D'(U)$ with

$$
\langle\omega,\varphi\rangle=\sum_{I,J}\omega_I\bigl(\sqrt{|g|}\,G^{IJ}\varphi_J\bigr)
$$

for all smooth $k$-forms $\varphi$ with compact support in $W$. If all $\omega_I$ are smooth functions, then $\langle\omega,\varphi\rangle$ is the $L^2$ product of $\sum_I\omega_I\,dx^I$ and $\varphi$ for these $\varphi$.

3. The components on $W$ of the distributional form $\Delta_H\omega$ are given by the formula of item 1, with the derivatives and products taken in $\mathcal D'(U)$.

## Depends on

- [Distributional differential forms on a closed Riemannian manifold](distributional-forms-on-a-closed-riemannian-manifold.md)
- [Riemannian Hodge star, codifferential, and Hodge Laplacian](riemannian-hodge-star-and-codifferential.md)

## Proof depends on

- [Principal symbol of the Hodge Laplacian](principal-symbol-of-the-hodge-laplacian.md), for the second-order part
- [Formal self-adjointness and energy of the Hodge Laplacian](hodge-energy-identity.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
