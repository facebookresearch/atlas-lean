# Restricting to a subgroup cannot increase the size of the coinvariants

Let $H$ be any subgroup of a finite group $G$ and restrict a finite-dimensional $F$-representation $V$ to $H$. Then

$$d_H(V)\leq d_G(V),\qquad \dim_F C_H(V)\leq \dim_F C_G(V).$$

Indeed, the quotient map between the coinvariant algebras goes from $C_G(V)$ onto $C_H(V)$ and preserves degree. Normality of $H$ is not required.

## Depends on

- [Subgroup](../../../GroupTheory/group-basics/subgroup.md)
- [Restriction of a group representation to a subgroup](../../../RepresentationTheory/representations-of-groups/restriction-induction-and-coinduction-of-represe/clifford-theory/restriction-to-a-subgroup.md)
- [The graded algebra of polynomial coinvariants](coinvariant-algebra.md)
- [Top degree of the coinvariant algebra](top-degree.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Every vector space has a basis](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- [Any two bases are indexed by sets of the same cardinality](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md), so the number of elements of a finite basis defines dimension over $F$.

## Proof depends on

- [The fixed subring of a group action](../invariants-of-finite-groups/fixed-subring.md)
- [The Hilbert ideal of a finite group representation](hilbert-ideal.md)
- [The graded algebra of polynomial coinvariants](coinvariant-algebra.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [The map of quotient rings induced by a ring homomorphism](../../commutative-rings/ideals-and-ideal-operations/induced-map-of-quotient-rings.md), for the map $C_G(V)\to C_H(V)$.
- [Graded Algebra](../../commutative-rings/homogeneous-ideals-and-their-radicals/graded-algebra.md), for the homogeneous parts of the two quotients.
- [A linearly independent family is no larger than a finite spanning set](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md), for the comparison of dimensions.

## Sources

- M. Kohls and M. Sezer, [*On the Top Degree of Coinvariants*](https://arxiv.org/pdf/1211.1876v2), arXiv:1211.1876v2 (12 November 2012), §3, Lemma 4 and its proof, p. 5. Published in *International Mathematics Research Notices* 2014, 6079–6093.
