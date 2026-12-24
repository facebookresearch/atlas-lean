# Passing to a subrepresentation cannot increase the size of the coinvariants

Let $G$ be a finite group, let $V$ be a finite-dimensional $F$-representation, and let $U\subseteq V$ be a $G$-invariant linear subspace. Then

$$d_G(U)\leq d_G(V),\qquad \dim_F C_G(U)\leq\dim_F C_G(V).$$

Restriction of polynomials induces a graded surjection $C_G(V)\to C_G(U)$. This assertion about the quotients does not require the restriction $F[V]^G\to F[U]^G$ on invariant rings to be onto.

## Depends on

- [Submodule](../../../Algebra/modules/submodule.md)
- [The graded algebra of polynomial coinvariants](coinvariant-algebra.md)
- [Top degree of the coinvariant algebra](top-degree.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Every vector space has a basis](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- [Any two bases are indexed by sets of the same cardinality](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md), so the number of elements of a finite basis defines dimension over $F$.
- [T-invariant subspace of a linear operator T on a vector space V, and the restriction T_W](../../../LinearAlgebra/linear-maps-and-duality/invariant-subspace.md), applied to the action of each $g\in G$.

## Proof depends on

- [The Hilbert ideal of a finite group representation](hilbert-ideal.md)
- [The graded algebra of polynomial coinvariants](coinvariant-algebra.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Expansion

Restriction of polynomial functions onto the subspace is surjective and takes the Hilbert ideal into the smaller representation’s Hilbert ideal. The comparison uses the induced quotient map.

## Sources

- M. Kohls and M. Sezer, [*On the Top Degree of Coinvariants*](https://arxiv.org/pdf/1211.1876v2), arXiv:1211.1876v2 (12 November 2012), §3, Lemma 5 and its proof, p. 5. Published in *International Mathematics Research Notices* 2014, 6079–6093.
