# Harmonic forms are exactly the closed and coclosed forms

Let $(M,g)$ be a compact oriented smooth Riemannian manifold of dimension $n$ without boundary.
Fix $0\le k\le n$. Write $\Omega^k(M)$ for its smooth real $k$-forms and $\Delta_H=dd^*+d^*d$
for the Hodge Laplacian, where $d$ is exterior differentiation and $d^*$ its formal $L^2$ adjoint. At the
endpoints take $d^*=0$ in degree zero and $d=0$ in degree $n$.

The target attributed to Warner and Jost (not read; unverified) is the following characterization. For every $\omega\in\Omega^k(M)$,

$$
\Delta_H\omega=0\quad\Longleftrightarrow\quad d\omega=0\ \text{and}\ d^*\omega=0.
$$

In other words, $\mathcal H^k(M)=\ker d\cap\ker d^*$ in degree $k$.

## Depends on

- [Smooth Forms](../../../../differential-forms-and-integration/manifold-differential-forms/smooth-forms.md)
- [Riemannian Hodge star, codifferential, and Hodge Laplacian](riemannian-hodge-star-and-codifferential.md)
- [Harmonic differential forms](harmonic-forms.md)
- [Closed Forms](../../../../differential-forms-and-integration/manifold-differential-forms/closed-forms.md)

## Proof depends on

- [Formal self-adjointness and energy of the Hodge Laplacian](hodge-energy-identity.md)
- [Positive-definite real or complex inner product](../../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)

## Expansion

The remaining statements are the two inclusions between the harmonic space and the intersection of the
closed and coclosed subspaces, with the endpoint degrees included.

## Sources

- F. W. Warner, [*Foundations of Differentiable Manifolds and Lie Groups*](https://doi.org/10.1007/978-1-4757-1799-0), Springer GTM 94, 1983, Ch. 6, §§6.4–6.5, Theorem 6.11 and Theorem 6.31, pp. 224–253 (not read; unverified).
- J. Jost, [*Riemannian Geometry and Geometric Analysis*](https://doi.org/10.1007/978-3-319-61860-9), 7th ed., Springer, 2017, Ch. 3, §3.3, Theorem 3.3.1 (not read; unverified).
