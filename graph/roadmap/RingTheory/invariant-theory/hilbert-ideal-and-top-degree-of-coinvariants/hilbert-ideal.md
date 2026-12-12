# The Hilbert ideal of a finite group representation

Let a finite group $G$ act linearly on a finite-dimensional vector space $V$ over a field $F$. Put $S=F[V]=\operatorname{Sym}_F(V^*)$, the polynomial algebra on the dual space. The action on a linear form $\ell$ sends it to $\ell\circ g^{-1}$ for $g\in G$, and it extends to $S$. Write $S^G_+$ for the positive-degree part of the invariant ring. The **Hilbert ideal** is

$$I_G(V)=S\,S^G_+.$$

Its generators are homogeneous invariant polynomials of positive degree, but the ideal is taken in the whole polynomial algebra $S$.

## Depends on

- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Action of a monoid or a group on a set](../../../GroupTheory/permutation-groups/group-actions/group-action.md), for the underlying action of $G$.
- [ODual](../../../LinearAlgebra/linear-maps-and-duality/the-o-linear-dual-of-a-module-over-an-o-algebra/odual.md), for $V^*=\operatorname{Hom}_F(V,F)$.

## Proof depends on

None; this page gives a definition.

## Expansion

The remaining prerequisites are the action by linear automorphisms on the dual, its extension to the graded symmetric algebra, and the positive-degree part of the fixed subring that generates the Hilbert ideal.

## Related results

- [The fixed subring of a group action](https://github.com/facebookresearch/atlas-lean/blob/d5e5adcbbd57c59eeab234ee7d9bb6ab2bb4464a/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/fixed-subring.md), for the fixed subring before taking its positive-degree part.
- [Invariant polynomial of a matrix group](../finiteness-of-rings-of-invariants/is-invariant.md), for the complex matrix-group setting.
- [Homogeneous component of the invariant ring](../poincar-series-of-modular-invariant-rings/invariant-component.md), for homogeneous invariants over a prime field.

## Sources

- M. Kohls and M. Sezer, [*On the Top Degree of Coinvariants*](https://arxiv.org/pdf/1211.1876v2), arXiv:1211.1876v2 (12 November 2012), §1, p. 1, the notation for the action on the polynomial algebra and the definition of the Hilbert ideal. Published in *International Mathematics Research Notices* 2014, 6079–6093.
