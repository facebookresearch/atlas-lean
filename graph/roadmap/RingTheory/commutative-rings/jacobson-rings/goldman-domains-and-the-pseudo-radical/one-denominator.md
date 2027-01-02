# A single denominator generates the fraction field of a Goldman domain

Let $D$ be a commutative integral domain with fraction field $K$. The following conditions are equivalent:

1. $D$ is a Goldman domain.
2. Some $u\in K$ generates $K$ as a $D$-algebra.
3. There is a nonzero $s\in D$ with $K=D[1/s]$.
4. The pseudo-radical $P^*(D)$ contains a nonzero element.

In fact, every nonzero $s\in P^*(D)$ satisfies $D[1/s]=K$.

## Depends on

- [Fraction classes of an integral domain form a field](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [The canonical map into the field of fractions is injective](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [Goldman domain](goldman-domain.md)
- [Pseudo-radical of a commutative ring](pseudo-radical.md)

## Proof depends on

- [Prime ideal of a commutative ring](../../ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [A product of generator denominators gives the fraction field](product-of-generator-denominators.md)

## Expansion

The [denominator-product lemma](product-of-generator-denominators.md) gives a single element to invert from any finite list of fraction-field generators. Prime correspondence relates the primes of that localization to the primes that avoid the powers of the chosen element. The remaining proof dependency is the field criterion used when only the zero prime survives: a domain with no nonzero prime ideals is a field.

## Sources

- Robert W. Gilmer, Jr., [*The pseudo-radical of a commutative ring*](https://msp.org/pjm/1966/19-2/pjm-v19-n2-p10-s.pdf), Pacific Journal of Mathematics **19**, no. 2 (1966), 275–284, §3, Lemma 3(a)–(c) and proof, p. 278, including the choice of $s$ in the pseudo-radical.
- Dario Spirito, [*Isolated points of the Zariski space*](https://nyjm.albany.edu/j/2022/28-32p.pdf), *New York Journal of Mathematics* **28** (2022), 800–823, §4, p. 806, immediately before Proposition 4.1, for the name of this class of domains and its characterization using one generator.
