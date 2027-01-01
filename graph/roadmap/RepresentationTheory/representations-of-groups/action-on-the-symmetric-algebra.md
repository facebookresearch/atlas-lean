# The action of a group on the symmetric algebra of a representation

Let $R$ be a commutative ring, let $G$ be a group, and let $\rho$ be a representation of $G$ on an $R$-module $M$. Let $\iota:M\to\operatorname{Sym}_R(M)$ be the [canonical map](../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/canonical-generator-map.md) into the [symmetric algebra](../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/symmetric-algebra.md).

For $g\in G$ let $\sigma_g:\operatorname{Sym}_R(M)\to\operatorname{Sym}_R(M)$ be the $R$-algebra homomorphism that [extends](../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/universal-property.md) the $R$-linear map $\iota\circ\rho(g)$. It is the only one with

$$
\sigma_g(\iota(m))=\iota(\rho(g)m)\qquad\text{for all }m\in M.
$$

The **action of $G$ on the symmetric algebra** is $g\cdot z=\sigma_g(z)$. It is an action by $R$-algebra automorphisms: $\sigma_1$ is the identity and $\sigma_{gh}=\sigma_g\circ\sigma_h$ for all $g,h\in G$. It preserves the [degree](../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/grading-by-degree.md): $\sigma_g$ maps the degree-$d$ part $\operatorname{Sym}^d_R(M)$ onto itself for every $d\ge0$.

For a representation of $G$ on a finite-dimensional vector space $V$ over a field $F$, applying this to the [dual representation](dual-of-a-representation.md) on $V^*$ gives the action of $G$ on the polynomial algebra $\operatorname{Sym}_F(V^*)$ with $g\cdot\ell=\ell\circ g^{-1}$ for linear forms $\ell$.

## Depends on

- [The dual of a representation](dual-of-a-representation.md)
- [The canonical linear map into the symmetric algebra](../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/canonical-generator-map.md)
- [The symmetric algebra of a semimodule](../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/symmetric-algebra.md)
- [Extending a linear map out of the generators](../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/universal-property.md)
- [The symmetric algebra is graded by degree](../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/grading-by-degree.md)
- [Action of a monoid or a group on a set](../../GroupTheory/permutation-groups/group-actions/group-action.md)

## Proof depends on

None. The rules for $\sigma_1$ and $\sigma_{gh}$ follow from the uniqueness of the extension, and the degree is read off on products of generators.

## Expansion

Compare the general construction, for a module over a commutative ring, with a published account. The sources cited below give the case of the polynomial functions on a representation.

## Sources

- M. Kohls and M. Sezer, [*On the Top Degree of Coinvariants*](https://arxiv.org/pdf/1211.1876v2), arXiv:1211.1876v2 (12 November 2012), §1, p. 1, published in *International Mathematics Research Notices* 2014, 6079–6093: background, for the action on the polynomial algebra of a finite-dimensional representation.
- Jonathan Elmer and Martin Kohls, *Zero-separating invariants for linear algebraic groups*, *Proceedings of the Edinburgh Mathematical Society* (2) **59** (2016), no. 4, 911–924, doi:[10.1017/S0013091515000322](https://doi.org/10.1017/S0013091515000322); in the numbering of arXiv:1402.6608v1, p. 1: background, for the same action and the grading of $\operatorname{Sym}_k(V^*)$.
- The construction for a module over a commutative ring and the stated properties are derived here.
