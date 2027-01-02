# Distributional differential forms on a closed Riemannian manifold

Let $(M,g)$ be a compact oriented smooth Riemannian manifold of dimension $n$ without boundary, let $0\le k\le n$, and give the space $\Omega^k(M)$ of smooth real $k$-forms its Fréchet topology of uniform convergence of all derivatives of the components in charts on compact sets.

A **distributional $k$-form** on $M$ is a continuous linear functional $\omega\colon\Omega^k(M)\to\mathbb R$. Its value at $\varphi$ is written $\langle\omega,\varphi\rangle$.

- A smooth form $\omega\in\Omega^k(M)$ **represents** the distributional form $\varphi\mapsto\langle\omega,\varphi\rangle_{L^2}$. Different smooth forms represent different distributional forms.
- The [Hodge Laplacian](riemannian-hodge-star-and-codifferential.md) of a distributional $k$-form $\omega$ is the distributional $k$-form $\Delta_H\omega$ with

$$
\langle\Delta_H\omega,\varphi\rangle=\langle\omega,\Delta_H\varphi\rangle\qquad(\varphi\in\Omega^k(M)).
$$

If $\omega$ is represented by a smooth form, then $\Delta_H\omega$ is represented by the Hodge Laplacian of that form. For a smooth form $\eta$, the equation $\Delta_H\omega=\eta$ holds distributionally if $\Delta_H\omega$ is represented by $\eta$, that is, if $\langle\omega,\Delta_H\varphi\rangle=\langle\eta,\varphi\rangle_{L^2}$ for all $\varphi\in\Omega^k(M)$.

## Depends on

- [Smooth Forms](../../../../differential-forms-and-integration/manifold-differential-forms/smooth-forms.md)
- [Riemannian Hodge star, codifferential, and Hodge Laplacian](riemannian-hodge-star-and-codifferential.md)

## Proof depends on

- [Formal self-adjointness and energy of the Hodge Laplacian](hodge-energy-identity.md), for the agreement with the Hodge Laplacian of smooth forms

## Expansion

The two agreements with smooth forms are checked with this page. It remains to compare the conventions with a textbook.

## Sources

- The definition is stated here in the form in which the pages of this folder use it.
