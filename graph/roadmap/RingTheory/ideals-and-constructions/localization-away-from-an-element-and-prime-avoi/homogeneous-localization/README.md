# Homogeneous localization

The numerator and denominator of a degree-zero fraction must have the same degree; neither has to be in degree zero. The ambient localization supplies the equality test, even when some denominators are zero divisors. The first pages separate the quotient-set construction from the ring maps that require a grading. The final pages compare denominators and detect units at primes.

## Equal-degree classes and scalars

- [Classes of fractions with numerator and denominator in one component](equal-degree-fractions.md)
- [Forgetting the common degree gives an injection into the localization](forgetting-the-common-degree.md)
- [The coefficient map from the degree-zero ring](degree-zero-coefficients.md)

## Powers of one denominator

- [Representing an element away from one homogeneous denominator](powers-of-a-homogeneous-denominator.md)
- [Every sufficiently large power clears a homogeneous denominator](clearing-denominators.md)

## At a prime

- [Testing a homogeneous fraction for invertibility at a prime](unit-test-at-a-prime.md)
- [Homogeneous localization at a prime is local](locality-at-a-prime.md)

## Changing the ring or the denominator

- [The map between homogeneous localizations induced by a graded map](graded-maps.md)
- [Passing from one denominator to a product with a homogeneous factor](map-away-from-a-product.md)
- [The degree-zero ring away from a product as a principal localization](localizing-a-second-time.md)

## Related results

- [Induced map on localizations away from an element](../exists-ring-hom-away-comp-eq.md)
- [Homogeneous Localization Module](../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/homogeneous-localization-module.md)
- [The preimage of a basic open under `Proj.map`](../../../../AlgebraicGeometry/schemes-and-morphisms/projective-spectrum-of-a-graded-ring/is-pullback-away-map.md)
- [Lift comp away Map](../../../../AlgebraicGeometry/schemes-and-morphisms/projective-spectrum-of-a-graded-ring/lift-comp-away-map.md)
- [Testing primality using only homogeneous elements](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/testing-primality-on-homogeneous-pairs.md)
- [Fractions representing elements of an affine blowup chart](https://github.com/facebookresearch/atlas-lean/blob/9e885141780c33ec7d8293980028f6a70223e872/graph/roadmap/RingTheory/ideals-and-constructions/affine-dilatations/chart-fractions.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, §10.57](https://stacks.math.columbia.edu/tag/00JM), definitions of the chart and prime fraction rings.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Constructions of Schemes, Lemma 27.8.1](https://stacks.math.columbia.edu/tag/01M4), comparison of the rings of nested standard opens.
