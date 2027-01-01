# Principal symbol of the codifferential

Let $(M,g)$ be an oriented smooth Riemannian manifold of dimension $n$ without boundary, and fix $0\le k\le n$. Write
$\Omega^k(M)$ for its smooth real $k$-forms, with $\Omega^{-1}(M)=0$, and extend the
[codifferential](riemannian-hodge-star-and-codifferential.md) $d^*:\Omega^k(M)\to\Omega^{k-1}(M)$ complex-linearly to
complex forms.

Use the Fourier convention $\sigma(\partial_j)=i\xi_j$. Then $d^*$ is a differential operator of order at most one. At
$x\in M$ and a nonzero covector $\xi\in T_x^*M$, its [principal symbol](../../../../../../../Analysis/operator-theory/elliptic-pseudodifferential-operators/pseudodifferential-operators-on-manifolds.md) of order one is

$$
\sigma_1(d^*)(x,\xi):\Lambda^kT_x^*M\otimes\mathbb C\longrightarrow\Lambda^{k-1}T_x^*M\otimes\mathbb C,\qquad
\eta\longmapsto-i\,\iota_{\xi^\sharp}\eta.
$$

Here $\xi^\sharp\in T_xM$ is the tangent vector with $g_x(\xi^\sharp,v)=\xi(v)$ for every $v\in T_xM$, and
$\iota_v\eta=\eta(v,\cdot,\dots,\cdot)$ is [contraction](../../../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/contraction-on-exterior-powers/contract-left.md) by a
tangent vector $v$. For $k=0$ the target is zero, and so is the symbol.

## Depends on

- [Smooth Forms](../../../../differential-forms-and-integration/manifold-differential-forms/smooth-forms.md)
- [Riemannian Hodge star, codifferential, and Hodge Laplacian](riemannian-hodge-star-and-codifferential.md)
- [Coordinate invariance and pseudodifferential operators on manifolds](../../../../../../../Analysis/operator-theory/elliptic-pseudodifferential-operators/pseudodifferential-operators-on-manifolds.md), for the principal symbol on the complexified form bundles.
- [Contract Left](../../../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/contraction-on-exterior-powers/contract-left.md)

## Proof depends on

- [Characterising the exterior derivative on global forms](../../../../differential-forms-and-integration/manifold-differential-forms/characterising-the-exterior-derivative.md): the product rule.
- [The determinant pairing on simple wedges](../../../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/hodge-star-and-wedge-pairings/determinant-pairing-on-simple-wedges.md): the inner product of forms at a point.
- [Contract Left apply ιMulti](../../../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/contraction-on-exterior-powers/contract-left-apply-multi.md): contraction of a simple wedge.
- [Expansion of a determinant along a row](../../../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/determinant-expansion-along-a-row.md)
- [Polynomial Fourier symbols of differential operators on tempered distributions](../../../../../../../Analysis/distributions/fourier-transforms-of-tempered-distributions/fourier-symbol-of-a-constant-coefficient-operator-on-tempered-distributions.md): the symbol of $\partial_j$.
- [Kohn–Nirenberg quantization and pseudolocality](../../../../../../../Analysis/operator-theory/pseudodifferential-calculus/kohn-nirenberg-quantization.md): a differential operator as the quantization of its symbol.

## Expansion

Find the statement in the cited chapters and compare it with the one above. The listed prerequisites suffice for the proof.

## Sources

- F. W. Warner, [*Foundations of Differentiable Manifolds and Lie Groups*](https://doi.org/10.1007/978-1-4757-1799-0), Springer GTM 94, 1983, Ch. 6, §§6.4–6.5, Theorem 6.11 and Theorem 6.31, pp. 224–253 (not read; unverified).
- J. Jost, [*Riemannian Geometry and Geometric Analysis*](https://doi.org/10.1007/978-3-319-61860-9), 7th ed., Springer, 2017, Ch. 3, §3.3, Theorem 3.3.1 (not read; unverified).
