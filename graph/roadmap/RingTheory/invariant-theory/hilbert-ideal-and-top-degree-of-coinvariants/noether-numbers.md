# Noether numbers for a representation and its group over a fixed field

Let $F$ be a field and $G$ a finite group. For a finite-dimensional $F$-representation $V$, write $\beta_F(G,V)$ for the least degree bound $b$ such that homogeneous invariant polynomials of degrees at most $b$ generate $F[V]^G$ as an $F$-algebra. The **Noether number of $G$ over $F$** is the supremum of $\beta_F(G,V)$ over finite-dimensional $F$-representations $V$ of $G$. Denote it by $\beta_F(G)$. This is a generator-degree invariant of the invariant algebra, rather than a degree of the quotient by the Hilbert ideal.

## Depends on

- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Action of a monoid or a group on a set](../../../GroupTheory/permutation-groups/group-actions/group-action.md), for the action underlying the representation.
- [Finitely generated algebra](../../algebras-and-differentials/finitely-generated-algebra.md), for generation as an $F$-algebra.
- [Finiteness over a subring containing the invariants](../module-finite-and-finite-type-of-finite.md), applied to the polynomial ring over $F$ and its fixed subring, for finite generation of the invariant algebra.

## Proof depends on

None; this page gives a definition.

## Expansion

Use homogeneous algebra generation and the finite-generation theorem for invariant rings of finite groups; the field is held fixed while the representation varies.

## Related results

- [The fixed subring of a group action](https://github.com/facebookresearch/atlas-lean/blob/d5e5adcbbd57c59eeab234ee7d9bb6ab2bb4464a/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/fixed-subring.md), for the fixed-subring construction.
- [Invariant polynomial of a matrix group](../finiteness-of-rings-of-invariants/is-invariant.md), for invariant polynomials in the complex matrix case.

## Sources

- M. Kohls and M. Sezer, [*On the Top Degree of Coinvariants*](https://arxiv.org/pdf/1211.1876v2), arXiv:1211.1876v2 (12 November 2012), §1, p. 1, definitions immediately before the Hilbert ideal. Published in *International Mathematics Research Notices* 2014, 6079–6093.
