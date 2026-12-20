# Principal symbol of the Hodge Laplacian

Let $(M,g)$ be a compact oriented smooth Riemannian manifold of dimension $n$ without boundary.
Fix $0\le k\le n$. Write $\Omega^k(M)$ for its smooth real $k$-forms and $\Delta_H=dd^*+d^*d$
for the Hodge Laplacian, where $d$ is exterior differentiation and $d^*$ its formal $L^2$ adjoint.

Use the Fourier convention $\sigma(\partial_j)=i\xi_j$. The target attributed to Warner and Jost (not read; unverified) is that
$\Delta_H$ is elliptic of order two. At $x\in M$ and a nonzero covector $\xi\in T_x^*M$, its principal symbol is

$$
\sigma_2(\Delta_H)(x,\xi)=|\xi|_g^2\operatorname{Id}_{\Lambda^k T_x^*M},
$$

an invertible endomorphism of the form fibre. Here $|\xi|_g$ is the dual metric norm. In dimension zero
there are no nonzero covectors at which to test the symbol.

## Depends on

- [Smooth Forms](../../../../differential-forms-and-integration/manifold-differential-forms/smooth-forms.md)
- [Riemannian Hodge star, codifferential, and Hodge Laplacian](riemannian-hodge-star-and-codifferential.md)

## Proof depends on

- [Coordinate invariance and pseudodifferential operators on manifolds](../../../../../../../Analysis/operator-theory/elliptic-pseudodifferential-operators/pseudodifferential-operators-on-manifolds.md), for the principal symbol on the complexified form bundle.
- Principal symbols of first-order operators on forms and their composition law.

## Expansion

The statements still to separate are the symbols of exterior differentiation and its formal adjoint,
the degree-two symbol on forms and its invertibility away from the zero section.

## Sources

- F. W. Warner, [*Foundations of Differentiable Manifolds and Lie Groups*](https://doi.org/10.1007/978-1-4757-1799-0), Springer GTM 94, 1983, Ch. 6, §§6.4–6.5, Theorem 6.11 and Theorem 6.31, pp. 224–253 (not read; unverified).
- J. Jost, [*Riemannian Geometry and Geometric Analysis*](https://doi.org/10.1007/978-3-319-61860-9), 7th ed., Springer, 2017, Ch. 3, §3.3, Theorem 3.3.1 (not read; unverified).
