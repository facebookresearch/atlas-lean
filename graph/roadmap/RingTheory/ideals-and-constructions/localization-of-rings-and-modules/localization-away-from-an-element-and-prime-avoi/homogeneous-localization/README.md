# Homogeneous localization

Let $A$ be a commutative ring with identity, $S$ a multiplicative submonoid, and $(A_i)_{i\in D}$ any indexed family of subsets of $A$. Form representatives $(i,a,s)$ with $a,s\in A_i$ and $s\in S$. The **homogeneous localization** for this family is the set of equivalence classes obtained by identifying two representatives exactly when their fractions coincide in the ordinary localization $S^{-1}A$. Concretely,

$$
 (i,a,s)\sim(j,b,t)\quad\Longleftrightarrow\quad u(at-bs)=0\text{ for some }u\in S.
$$

The indices of the two representatives do not have to agree. This construction of a quotient set requires no grading laws on the subsets and does not assert that the quotient is a ring for an arbitrary family.

## Idea

Ordinary localization allows any numerator with an allowed denominator. Here the two must be homogeneous of the same degree, which is why the resulting fractions describe a degree-zero part.

Related reading: [Induced map on localizations away from an element](../exists-ring-hom-away-comp-eq.md), [Homogeneous Localization Module](../../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/homogeneous-localization-module.md), [The preimage of a basic open under `Proj.map`](../../../../../AlgebraicGeometry/schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-spectrum-of-a-graded-ring/is-pullback-away-map.md), [Lift comp away Map](../../../../../AlgebraicGeometry/schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-spectrum-of-a-graded-ring/lift-comp-away-map.md), [Testing primality using only homogeneous elements](../../../../commutative-rings/homogeneous-ideals-and-their-radicals/testing-primality-on-homogeneous-pairs.md).

## Statements

- [Classes of fractions with numerator and denominator in one component](equal-degree-fractions.md)
- [Forgetting the common degree gives an injection into the localization](forgetting-the-common-degree.md) — embeds the degree-zero fractions in the ordinary localization.
- [The coefficient map from the degree-zero ring](degree-zero-coefficients.md) — places degree-zero scalars in the localized ring.
- [Representing an element away from one homogeneous denominator](powers-of-a-homogeneous-denominator.md) — describes representatives when one homogeneous element is inverted.
- [Every sufficiently large power clears a homogeneous denominator](clearing-denominators.md) — identifies when a graded numerator can be recovered after multiplication by a power.
- [Testing a homogeneous fraction for invertibility at a prime](unit-test-at-a-prime.md) — detects invertibility through the underlying localized element.
- [Homogeneous localization at a prime is local](locality-at-a-prime.md) — shows why localizing at a prime gives a local ring.
- [The map between homogeneous localizations induced by a graded map](graded-maps.md) — transports the construction along grading-preserving maps.
- [Passing from one denominator to a product with a homogeneous factor](map-away-from-a-product.md) — gives the algebra map used in a second localization.
- [The degree-zero ring away from a product as a principal localization](localizing-a-second-time.md) — identifies the target of that map as another localization.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, §10.57](https://stacks.math.columbia.edu/tag/00JM), definitions of the chart and prime fraction rings.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Constructions of Schemes, Lemma 27.8.1](https://stacks.math.columbia.edu/tag/01M4), comparison of the rings of nested standard opens.
