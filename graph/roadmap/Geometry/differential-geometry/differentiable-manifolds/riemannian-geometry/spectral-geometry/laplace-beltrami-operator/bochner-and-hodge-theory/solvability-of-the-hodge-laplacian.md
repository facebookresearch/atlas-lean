# Solvability of the Hodge equation on smooth forms

Let $(M,g)$ be a compact oriented smooth Riemannian manifold of dimension $n$ without boundary.
Fix $0\le k\le n$. Write $\Omega^k(M)$ for its smooth real $k$-forms and $\Delta_H=dd^*+d^*d$
for the Hodge Laplacian, where $d$ is exterior differentiation and $d^*$ its formal $L^2$ adjoint.
Write $\mathcal H^k(M)=\{\omega\in\Omega^k(M):\Delta_H\omega=0\}$ for the harmonic space.

The target attributed to Warner and Jost (not read; unverified) is the following solvability criterion for each $\beta\in\Omega^k(M)$:

$$
\bigl(\exists\alpha\in\Omega^k(M),\ \Delta_H\alpha=\beta\bigr)
\quad\Longleftrightarrow\quad
\langle\beta,h\rangle_{L^2}=0\quad\text{for every }h\in\mathcal H^k(M).
$$

## Depends on

- [Smooth Forms](../../../../differential-forms-and-integration/manifold-differential-forms/smooth-forms.md)
- [Riemannian Hodge star, codifferential, and Hodge Laplacian](riemannian-hodge-star-and-codifferential.md)
- [Harmonic differential forms](harmonic-forms.md)
- [Positive-definite real or complex inner product](../../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)

## Proof depends on

- [Fredholm property and index stability of elliptic pseudodifferential operators](../../../../../../../Analysis/operator-theory/elliptic-pseudodifferential-operators/fredholm-property-and-index-of-elliptic-psidos.md), for closed range and the adjoint kernel on the complexified form bundle.
- [Formal self-adjointness and energy of the Hodge Laplacian](hodge-energy-identity.md)
- [Principal symbol of the Hodge Laplacian](principal-symbol-of-the-hodge-laplacian.md)
- [Smoothness of distributional solutions for the Hodge Laplacian](regularity-of-the-hodge-laplacian.md)
- [Finite dimension of the space of harmonic forms](finite-dimensional-harmonic-space.md)
- The self-adjoint realization of the Hodge Laplacian in $L^2$.

## Expansion

The remaining statements are the Fredholm alternative for self-adjoint elliptic operators on a closed
manifold and the smooth solvability criterion on the orthogonal complement of the harmonic forms.
The bundle formulation also requires a comparison between real forms and their complexification.

## Sources

- F. W. Warner, [*Foundations of Differentiable Manifolds and Lie Groups*](https://doi.org/10.1007/978-1-4757-1799-0), Springer GTM 94, 1983, Ch. 6, §§6.4–6.5, Theorem 6.11 and Theorem 6.31, pp. 224–253 (not read; unverified).
- J. Jost, [*Riemannian Geometry and Geometric Analysis*](https://doi.org/10.1007/978-3-319-61860-9), 7th ed., Springer, 2017, Ch. 3, §3.3, Theorem 3.3.1 (not read; unverified).
