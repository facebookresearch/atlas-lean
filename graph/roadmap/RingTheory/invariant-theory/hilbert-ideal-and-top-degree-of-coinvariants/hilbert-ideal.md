# The Hilbert ideal of a finite group representation

Let a finite group $G$ act linearly on a finite-dimensional vector space $V$ over a field $F$. Put $S=F[V]=\operatorname{Sym}_F(V^*)$, the polynomial algebra on the dual space. The action on a linear form $\ell$ sends it to $\ell\circ g^{-1}$ for $g\in G$, and it extends to $S$. Write $S^G_+$ for the positive-degree part of the invariant ring. The **Hilbert ideal** is

$$I_G(V)=S\,S^G_+.$$

Its generators are homogeneous invariant polynomials of positive degree, but the ideal is taken in the whole polynomial algebra $S$.

## Depends on

- [The fixed subring of a group action](../invariants-of-finite-groups/fixed-subring.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Action of a monoid or a group on a set](../../../GroupTheory/permutation-groups/group-actions/group-action.md), for the underlying action of $G$.
- [ODual](../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/the-o-linear-dual-of-a-module-over-an-o-algebra/odual.md), for $V^*=\operatorname{Hom}_F(V,F)$.
- [The dual of a representation](../../../RepresentationTheory/representations-of-groups/dual-of-a-representation.md), for the action $\ell\mapsto\ell\circ g^{-1}$ on $V^*$.
- [The symmetric algebra of a semimodule](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/symmetric-algebra.md), for $S=\operatorname{Sym}_F(V^*)$.
- [The symmetric algebra is graded by degree](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/grading-by-degree.md), for the degree of a polynomial.
- [The action of a group on the symmetric algebra of a representation](../../../RepresentationTheory/representations-of-groups/action-on-the-symmetric-algebra.md), for the action on $S$.
- [The fixed subring of a degree-preserving action is graded](../invariants-of-finite-groups/grading-of-the-fixed-subring.md), for the positive-degree part $S^G_+$.

## Proof depends on

None; this page gives a definition.

## Related results

- [Invariant polynomial of a matrix group](../finiteness-of-rings-of-invariants/is-invariant.md), for the complex matrix-group setting.
- [Homogeneous component of the invariant ring](../poincar-series-of-modular-invariant-rings/invariant-component.md), for homogeneous invariants over a prime field.

## Sources

- M. Kohls and M. Sezer, [*On the Top Degree of Coinvariants*](https://arxiv.org/pdf/1211.1876v2), arXiv:1211.1876v2 (12 November 2012), §1, p. 1, the notation for the action on the polynomial algebra and the definition of the Hilbert ideal. Published in *International Mathematics Research Notices* 2014, 6079–6093.
