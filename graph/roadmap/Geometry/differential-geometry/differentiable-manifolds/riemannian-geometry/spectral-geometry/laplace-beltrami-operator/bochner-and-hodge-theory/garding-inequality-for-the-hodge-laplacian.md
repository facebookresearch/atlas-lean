# Gårding inequality for the Hodge Laplacian

Let $(M,g)$ be a compact oriented smooth Riemannian manifold of dimension $n$ without boundary.
Fix an integer $0\le k\le n$. On smooth real $k$-forms write $\|\cdot\|_2$ for the norm obtained
by integrating the squared pointwise metric norm against Riemannian volume and taking the square root.
Let $\nabla$ be the connection on forms induced by the Levi-Civita connection. Use the same
$L^2$ norm convention for covariant derivatives, with the induced tensor metric.
Write $d$ for exterior differentiation and $d^*$ for its formal $L^2$ adjoint, with $d^*=0$
in degree zero and $d=0$ in degree $n$. Set $\Delta_H=dd^*+d^*d$.

There is a constant $C>0$ depending only on $(M,g)$ and $k$ such that every smooth real
$k$-form $\omega$ satisfies

$$
\|\omega\|_2^2+\|\nabla\omega\|_2^2
\le C\bigl(\langle\Delta_H\omega,\omega\rangle_{L^2}+\|\omega\|_2^2\bigr),
$$

where the pairing is the integral of the pointwise metric inner product.

## Depends on

- [Smooth Forms](../../../../differential-forms-and-integration/manifold-differential-forms/smooth-forms.md)
- [Riemannian volume](../../../riemannian-volume/riemannian-volume.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../../levi-civita-connection/levi-civita-exists-unique.md)
- [Riemannian Hodge star, codifferential, and Hodge Laplacian](riemannian-hodge-star-and-codifferential.md)

## Proof depends on

- [Principal symbol of the Hodge Laplacian](principal-symbol-of-the-hodge-laplacian.md)
- [Formal self-adjointness and energy of the Hodge Laplacian](hodge-energy-identity.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

Check the source for the first-order estimate, including the lower-order $L^2$ term,
and identify the norm used there.

## Sources

- Background on the Hodge problem: F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94 (1983), Ch. 6, §§6.4–6.5, DOI 10.1007/978-1-4757-1799-0.
