# A simple overring with zero Jacobson radical in finite dimension

Let $D$ be a commutative integral domain of finite Krull dimension with fraction field $K$. Suppose its Jacobson radical $J(D)$ is nonzero and its pseudo-radical $P^*(D)$ is zero. There is an element $t\in K$ such that

$$J(D[t])=(0),$$

where the simple overring $D[t]$ is the smallest subring of $K$ containing $D$ and $t$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Fraction classes of an integral domain form a field](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [The canonical map into the field of fractions is injective](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [Ideal of a ring](../../ideals-and-ideal-operations/ideal.md)
- [Krull dimension of a commutative semiring](../../../local-rings/krull-dimension/krull-dimension.md)
- [Jacobson radical of a commutative ring](../../ideals-and-ideal-operations/prime-ideals-and-radicals/jacobson-radical.md)
- [Pseudo-radical of a commutative ring](pseudo-radical.md)
- [Overring of an integral domain](overring.md)

## Proof depends on

- [The pseudo-radical stays zero in the Jacobson radical construction](zero-pseudo-radical-after-inversion.md), for the pseudo-radical at the next step.
- [The dimension drops on inverting a Jacobson radical element in Gilmer’s construction](dimension-drop-after-inversion.md), for strict descent in finite Krull dimension.
- [Localization inside the total ring of fractions](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-in-the-total-ring-of-fractions.md), for the subring obtained by adjoining an inverse.
- [Inverting a nonzero element preserves the domain property](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-away-from-an-element-and-prime-avoi/domain-after-inverting-a-nonzero-element.md), for the domain hypothesis at each step.
- [The total ring of fractions after localization at non-zero-divisors](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/total-ring-of-fractions-after-localization.md), for using the same fraction field throughout.
- [A nonzero ideal of an overring meets the original domain nontrivially](nonzero-contraction-from-an-overring.md), for choosing each new denominator in $D$ when the current Jacobson radical is nonzero.
- [Successive principal localizations invert the product](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-away-from-an-element-and-prime-avoi/successive-principal-localizations.md), for keeping a single denominator from $D$.
- [Intersecting ideals that avoid finitely many regular elements](avoidance.md), for the existence of a nonzero prime when the pseudo-radical vanishes.
- [Prime ideal of a commutative ring](../../ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md), for the zero prime in a domain.
- [Krull dimension of a commutative semiring](../../../local-rings/krull-dimension/krull-dimension.md), for the lower bound from a strict chain of two primes.
- [The pseudo-radical in dimension one](dimension-one.md), for the stopping case.

## Related results

- [Goldman domain](goldman-domain.md) and [A single denominator generates the fraction field of a Goldman domain](one-denominator.md) concern generation of the entire fraction field, rather than vanishing of the Jacobson radical.

## Sources

- Robert W. Gilmer, Jr., [*The pseudo-radical of a commutative ring*](https://msp.org/pjm/1966/19-2/pjm-v19-n2-p10-s.pdf), Pacific Journal of Mathematics **19**, no. 2 (1966), 275–284, §4, Theorem 5 and proof, p. 283; the dimension is Krull dimension.
