# Principal symbol of the exterior derivative

Let $M$ be a smooth manifold of dimension $n$ without boundary, and fix $0\le k\le n$. Write
$\Omega^k(M)$ for its smooth real $k$-forms, and extend [exterior differentiation](../../../../differential-forms-and-integration/manifold-differential-forms/exterior-derivative.md)
$d:\Omega^k(M)\to\Omega^{k+1}(M)$ complex-linearly to complex forms.

Use the Fourier convention $\sigma(\partial_j)=i\xi_j$. Then $d$ is a differential operator of order at most one. At
$x\in M$ and a nonzero covector $\xi\in T_x^*M$, its [principal symbol](../../../../../../../Analysis/operator-theory/elliptic-pseudodifferential-operators/pseudodifferential-operators-on-manifolds.md) of order one is

$$
\sigma_1(d)(x,\xi):\Lambda^kT_x^*M\otimes\mathbb C\longrightarrow\Lambda^{k+1}T_x^*M\otimes\mathbb C,\qquad
\eta\longmapsto i\,\xi\wedge\eta.
$$

For $k=n$ the target is zero, and so is the symbol.

## Depends on

- [Smooth Forms](../../../../differential-forms-and-integration/manifold-differential-forms/smooth-forms.md)
- [Exterior Derivative](../../../../differential-forms-and-integration/manifold-differential-forms/exterior-derivative.md)
- [Coordinate invariance and pseudodifferential operators on manifolds](../../../../../../../Analysis/operator-theory/elliptic-pseudodifferential-operators/pseudodifferential-operators-on-manifolds.md), for the principal symbol on the complexified form bundles.
- [Wedge Left](../../../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/contraction-and-left-exterior-multiplication/wedge-left.md)

## Proof depends on

- [Characterising the exterior derivative on global forms](../../../../differential-forms-and-integration/manifold-differential-forms/characterising-the-exterior-derivative.md): the product rule and the coordinate formula.
- [Polynomial Fourier symbols of differential operators on tempered distributions](../../../../../../../Analysis/distributions/fourier-transforms-of-tempered-distributions/fourier-symbol-of-a-constant-coefficient-operator-on-tempered-distributions.md): the symbol of $\partial_j$.
- [Kohn–Nirenberg quantization and pseudolocality](../../../../../../../Analysis/operator-theory/pseudodifferential-calculus/kohn-nirenberg-quantization.md): a differential operator as the quantization of its symbol.

## Expansion

Find the statement in the cited chapters and compare it with the one above. The listed prerequisites suffice for the proof.

## Sources

- F. W. Warner, [*Foundations of Differentiable Manifolds and Lie Groups*](https://doi.org/10.1007/978-1-4757-1799-0), Springer GTM 94, 1983, Ch. 6, §§6.4–6.5, Theorem 6.11 and Theorem 6.31, pp. 224–253 (not read; unverified).
- J. Jost, [*Riemannian Geometry and Geometric Analysis*](https://doi.org/10.1007/978-3-319-61860-9), 7th ed., Springer, 2017, Ch. 3, §3.3, Theorem 3.3.1 (not read; unverified).
