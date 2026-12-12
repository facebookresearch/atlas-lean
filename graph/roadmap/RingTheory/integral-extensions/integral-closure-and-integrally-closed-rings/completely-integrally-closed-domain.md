# Completely integrally closed domain

A commutative integral domain $R$ with fraction field $K$ is **completely integrally closed** (also called **completely normal**) if every $x\in K$ almost integral over $R$ belongs to $R$, identified with its image in $K$. In other words, the existence of a single $d\in R\setminus\{0\}$ with $dx^n\in R$ for all $n\geq0$ must force $x\in R$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Almost integral elements and a common denominator for their powers](almost-integral-element.md)

## Expansion

The construction uses the domain inside its own field of fractions, not integral closure in an arbitrary extension (Stacks, Definition 10.37.3). Statement prerequisites still needed locally are the fraction-field construction and the inclusion of the domain.

## Related results

- [Fraction classes of an integral domain form a field](https://github.com/facebookresearch/atlas-lean/blob/b415e207de8646d11c350e4037de67ec95d97624/graph/roadmap/Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [The canonical map into the field of fractions is injective](https://github.com/facebookresearch/atlas-lean/blob/b415e207de8646d11c350e4037de67ec95d97624/graph/roadmap/Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md)

## Sources

- R. Gilmer, [*On complete integral closure and Archimedean valuation domains*](https://doi.org/10.1017/S1446788700000458), J. Austral. Math. Soc. Ser. A 61 (1996), 377–380, pp. 377–378, opening definitions and the first paragraph on p. 378, for complete integral closedness in the quotient field.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, Definition 10.37.3(1)–(2), Tag 00GW](https://stacks.math.columbia.edu/tag/00GW), the fraction-field definition of complete normality.
