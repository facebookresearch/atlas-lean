# A single denominator generates the fraction field of a Goldman domain

Let $D$ be a commutative integral domain with fraction field $K$. The following conditions are equivalent:

1. $D$ is a Goldman domain.
2. Some $u\in K$ generates $K$ as a $D$-algebra.
3. There is a nonzero $s\in D$ with $K=D[1/s]$.
4. The pseudo-radical $P^*(D)$ contains a nonzero element.

In fact, every nonzero $s\in P^*(D)$ satisfies $D[1/s]=K$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Finitely generated algebra](../../../algebras-and-differentials/finitely-generated-algebra.md)
- [Goldman domain](goldman-domain.md)
- [Pseudo-radical of a commutative ring](pseudo-radical.md)

## Proof depends on

- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Finitely generated algebra](../../../algebras-and-differentials/finitely-generated-algebra.md)

## Expansion

The proof uses localization at the powers of one element, clearing finitely many denominators at once, and the fact that a domain whose only prime ideal is zero is a field.

## Related results

- [Fraction classes of an integral domain form a field](https://github.com/facebookresearch/atlas-lean/blob/b415e207de8646d11c350e4037de67ec95d97624/graph/roadmap/Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Prime ideal of a commutative ring](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/prime-ideal.md)

## Sources

- Robert W. Gilmer, Jr., [*The pseudo-radical of a commutative ring*](https://msp.org/pjm/1966/19-2/pjm-v19-n2-p10-s.pdf), Pacific Journal of Mathematics **19**, no. 2 (1966), 275–284, §3, Lemma 3(a)–(c) and proof, p. 278, including the choice of $s$ in the pseudo-radical.
- Dario Spirito, [*Isolated points of the Zariski space*](https://arxiv.org/pdf/2009.11141v1), arXiv:2009.11141v1 (2020), §4, p. 6, for the name and the single algebra generator.
