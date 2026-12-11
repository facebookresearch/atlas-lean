# Adjoining a fraction preserves vanishing of the Jacobson radical

Let $D$ be a commutative integral domain with fraction field $K$. If the Jacobson radical $J(D)$ is zero, then $J(D[t])$ is zero for each $t\in K$. Here $D[t]$ is the subring generated inside $K$ by $D$ and the specified fraction $t$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Units characterization of the Jacobson radical of a commutative ring](../../jacobson-radical-unit-characterization.md)

## Proof depends on

- [Intersecting ideals that avoid finitely many regular elements](avoidance.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-ideals-and-submodules/localization-prime-correspondence.md)

## Expansion

The proof needs extension of maximal ideals avoiding a denominator to the corresponding principal localization, and the fact that a nonzero ideal of an overring inside the fraction field meets the original domain nontrivially.

## Related results

- [Fraction classes of an integral domain form a field](https://github.com/facebookresearch/atlas-lean/blob/b415e207de8646d11c350e4037de67ec95d97624/graph/roadmap/Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Maximal ideal of a commutative ring](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)
- [Extension and contraction of ideals along a ring homomorphism](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)

## Sources

- Robert W. Gilmer, Jr., [*The pseudo-radical of a commutative ring*](https://msp.org/pjm/1966/19-2/pjm-v19-n2-p10-s.pdf), Pacific Journal of Mathematics **19**, no. 2 (1966), 275–284, §4, Theorem 4 and proof, p. 282.
