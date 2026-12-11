# Valuation domains of dimension greater than one are not completely integrally closed

Let $V$ be a valuation domain with fraction field $K$ and $\dim V>1$. Then some $z\in K\setminus V$ is almost integral over $V$. More explicitly, take a nonzero prime ideal $\mathfrak p$ strictly below the maximal ideal $\mathfrak m$, an element $0\ne x\in\mathfrak p$, and $y\in\mathfrak m\setminus\mathfrak p$. The element $z=1/y$ lies outside $V$, whereas $xz^n\in V$ for every $n\geq1$.

## Depends on

- [Valuation subrings of a field](https://github.com/facebookresearch/atlas-lean/blob/6e1014c77afdddf2beee6a453635a497c75b9edf/graph/roadmap/RingTheory/valuation-rings/discrete-valuation-rings/valuation-subring.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)
- [Fraction classes of an integral domain form a field](https://github.com/facebookresearch/atlas-lean/blob/b415e207de8646d11c350e4037de67ec95d97624/graph/roadmap/Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [The canonical map into the field of fractions is injective](https://github.com/facebookresearch/atlas-lean/blob/b415e207de8646d11c350e4037de67ec95d97624/graph/roadmap/Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md)
- [Krull dimension of a commutative semiring](../../local-rings/krull-dimension/krull-dimension.md)
- [Prime ideal of a commutative ring](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md)
- [Maximal ideal of a commutative ring](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)
- [Almost integral elements and a common denominator for their powers](almost-integral-element.md)
- [Completely integrally closed domain](completely-integrally-closed-domain.md)

## Proof depends on

- [Valuation subrings of a field](https://github.com/facebookresearch/atlas-lean/blob/6e1014c77afdddf2beee6a453635a497c75b9edf/graph/roadmap/RingTheory/valuation-rings/discrete-valuation-rings/valuation-subring.md)
- [Valuation rings are local](https://github.com/facebookresearch/atlas-lean/blob/6e1014c77afdddf2beee6a453635a497c75b9edf/graph/roadmap/RingTheory/valuation-rings/discrete-valuation-rings/valuation-ring-local.md)
- [Krull dimension of a commutative semiring](../../local-rings/krull-dimension/krull-dimension.md)
- [Prime ideal of a commutative ring](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md)
- [Maximal ideal of a commutative ring](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)
- [An element of a commutative ring is a unit if and only if it lies in no maximal ideal](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/unit-iff-in-no-maximal-ideal.md)
- [Almost integral elements and a common denominator for their powers](almost-integral-element.md)
- [Completely integrally closed domain](completely-integrally-closed-domain.md)

## Expansion

The proof uses comparison of a nonzero fraction and its inverse in a valuation ring, the prime-ideal test for powers of $y$, and the fact that an element of the maximal ideal is not a unit (Stacks, proof of Lemma 110.12.6). The valuation and ideal prerequisites linked at fixed companion revisions must be available locally for the complete proof route.

## Sources

- R. Gilmer, [*On complete integral closure and Archimedean valuation domains*](https://doi.org/10.1017/S1446788700000458), J. Austral. Math. Soc. Ser. A 61 (1996), 377–380, p. 378, first paragraph, for the rank obstruction; the explicit witness above is the one in the Stacks proof.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Examples, Lemma 110.12.6, proof, Tag 0F1Z](https://stacks.math.columbia.edu/tag/0F1Z), the construction of $1/y$ witnessing failure of complete normality; the completion and flatness conclusions of the lemma are not part of this statement.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, Definition 10.37.3, Tag 00GW](https://stacks.math.columbia.edu/tag/00GW), the common-denominator criterion.
