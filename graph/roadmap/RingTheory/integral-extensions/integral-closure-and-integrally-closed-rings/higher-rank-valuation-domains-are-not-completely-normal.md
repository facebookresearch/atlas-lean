# Valuation domains of dimension greater than one are not completely integrally closed

Let $V$ be a valuation domain with fraction field $K$. If the Krull dimension of $V$ is greater than one, then some $z\in K\setminus V$ is almost integral over $V$. Thus $V$ is not completely integrally closed in $K$.

## Proof

A chain of three distinct prime ideals gives a nonzero prime ideal $\mathfrak p$ strictly contained in the unique maximal ideal $\mathfrak m$ of $V$: take $\mathfrak p$ to be the middle prime. Choose any $0\ne x\in\mathfrak p$ and any $y\in\mathfrak m\setminus\mathfrak p$. Then $y$ is nonzero and is not a unit of $V$, so $z=1/y$ lies in $K\setminus V$. It lies in the localization $V_{\mathfrak p}$, which inverts every element of $V\setminus\mathfrak p$. The common-denominator lemma for this localization gives $xz^n\in V$ for every positive integer $n$. Hence $z$ is almost integral over $V$.

## Depends on

- [Valuation subrings of a field](../../valuation-rings/discrete-valuation-rings/valuation-subring.md)
- [Fraction classes of an integral domain form a field](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [The canonical map into the field of fractions is injective](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md)
- [Krull dimension of a commutative semiring](../../local-rings/krull-dimension/krull-dimension.md)
- [Almost integral elements and a common denominator for their powers](almost-integral-element.md)
- [Completely integrally closed domain](completely-integrally-closed-domain.md)

## Proof depends on

- [Prime ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Maximal ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [An element of a commutative ring is a unit if and only if it lies in no maximal ideal](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/unit-iff-in-no-maximal-ideal.md)
- [Valuation rings are local](../../valuation-rings/discrete-valuation-rings/valuation-ring-local.md)
- [Krull dimension of a commutative semiring](../../local-rings/krull-dimension/krull-dimension.md)
- [A nonzero prime supplies common denominators in its localization](valuation-prime-localization-almost-integral.md)
- [Almost integral elements and a common denominator for their powers](almost-integral-element.md)
- [Completely integrally closed domain](completely-integrally-closed-domain.md)

## Sources

- R. Gilmer, [*On complete integral closure and Archimedean valuation domains*](https://doi.org/10.1017/S1446788700000458), J. Austral. Math. Soc. Ser. A 61 (1996), 377–380, p. 378, first paragraph. Gilmer records Krull's Satz 8: a valuation domain is completely integrally closed exactly when its rank (its Krull dimension) is at most one. The proof above constructs a witness for the greater-than-one direction.
