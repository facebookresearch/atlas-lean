# Formal self-adjointness and energy of the Hodge Laplacian

Let $(M,g)$ be a compact oriented smooth Riemannian manifold of dimension $n$ without boundary.
Fix $0\le k\le n$. Write $\Omega^k(M)$ for its smooth real $k$-forms and $\Delta_H=dd^*+d^*d$
for the Hodge Laplacian, where $d$ is exterior differentiation and $d^*$ its formal $L^2$ adjoint. At the
endpoints take $d^*=0$ in degree zero and $d=0$ in degree $n$.

Then $\Delta_H$ is formally self-adjoint: for all $\alpha,\beta\in\Omega^k(M)$,

$$
\langle\Delta_H\alpha,\beta\rangle_{L^2}=\langle\alpha,\Delta_H\beta\rangle_{L^2}.
$$

For every $\omega\in\Omega^k(M)$ the energy identity holds, where $\|\eta\|_{L^2}^2=\langle\eta,\eta\rangle_{L^2}$:

$$
\langle\Delta_H\omega,\omega\rangle_{L^2}=\|d\omega\|_{L^2}^2+\|d^*\omega\|_{L^2}^2.
$$

In degree zero the term $\|d^*\omega\|_{L^2}^2$ vanishes, and in degree $n$ the term $\|d\omega\|_{L^2}^2$ vanishes.
Both statements are about smooth forms. They do not claim that $\Delta_H$ has a self-adjoint realization in $L^2$.

## Depends on

- [Smooth Forms](../../../../differential-forms-and-integration/manifold-differential-forms/smooth-forms.md)
- [Riemannian Hodge star, codifferential, and Hodge Laplacian](riemannian-hodge-star-and-codifferential.md)
- [Exterior Derivative](../../../../differential-forms-and-integration/manifold-differential-forms/exterior-derivative.md)
- [Positive-definite real or complex inner product](../../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)

## Proof depends on

- [Riemannian Hodge star, codifferential, and Hodge Laplacian](riemannian-hodge-star-and-codifferential.md): $d^*$ is the formal adjoint of $d$, for the two adjacent degrees.

## Sources

- F. W. Warner, [*Foundations of Differentiable Manifolds and Lie Groups*](https://doi.org/10.1007/978-1-4757-1799-0), Springer GTM 94, 1983, Ch. 6, §§6.4–6.5, Theorem 6.11 and Theorem 6.31, pp. 224–253 (not read; unverified).
- J. Jost, [*Riemannian Geometry and Geometric Analysis*](https://doi.org/10.1007/978-3-319-61860-9), 7th ed., Springer, 2017, Ch. 3, §3.3, Theorem 3.3.1 (not read; unverified).
