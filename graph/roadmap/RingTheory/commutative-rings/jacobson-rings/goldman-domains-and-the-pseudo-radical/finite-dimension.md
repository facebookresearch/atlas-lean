# A simple overring with zero Jacobson radical in finite dimension

Let $D$ be a commutative integral domain of finite Krull dimension with fraction field $K$. Suppose $J(D)\ne(0)$ but $P^*(D)=(0)$. Then there is an element $t\in K$ for which the simple overring $D[t]$ has $J(D[t])=(0)$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Ideal of a ring](../../ideal.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Units characterization of the Jacobson radical of a commutative ring](../../jacobson-radical-unit-characterization.md)
- [Krull dimension of a commutative semiring](../../../local-rings/krull-dimension/krull-dimension.md)
- [Pseudo-radical of a commutative ring](pseudo-radical.md)

## Proof depends on

- [Intersecting ideals that avoid finitely many regular elements](avoidance.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Krull dimension of a commutative semiring](../../../local-rings/krull-dimension/krull-dimension.md)
- [The pseudo-radical in dimension one](dimension-one.md)

## Expansion

The proof still needs dimension decrease on inverting a nonzero element of the Jacobson radical and preservation of zero pseudo-radical in that construction.

## Related results

- [Fraction classes of an integral domain form a field](https://github.com/facebookresearch/atlas-lean/blob/b415e207de8646d11c350e4037de67ec95d97624/graph/roadmap/Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Prime ideal of a commutative ring](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md)
- [Maximal ideal of a commutative ring](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)

## Sources

- Robert W. Gilmer, Jr., [*The pseudo-radical of a commutative ring*](https://msp.org/pjm/1966/19-2/pjm-v19-n2-p10-s.pdf), Pacific Journal of Mathematics **19**, no. 2 (1966), 275–284, §4, Theorem 5 and proof, p. 283; “finite-dimensional” there refers to ring dimension.
