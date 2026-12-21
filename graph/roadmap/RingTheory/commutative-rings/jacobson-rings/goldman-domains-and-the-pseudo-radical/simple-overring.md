# Adjoining a fraction preserves vanishing of the Jacobson radical

Let $D$ be a commutative integral domain with fraction field $K$. If the Jacobson radical $J(D)$ is zero, then $J(D[t])$ is zero for each $t\in K$. Here $D[t]$ is the subring generated inside $K$ by $D$ and the specified fraction $t$.

## Depends on

- [Jacobson radical of a commutative ring](../../ideals-and-ideal-operations/prime-ideals-and-radicals/jacobson-radical.md)
- [Fraction classes of an integral domain form a field](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [The canonical map into the field of fractions is injective](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Ideal of a ring](../../ideals-and-ideal-operations/ideal.md)
- [Units characterization of the Jacobson radical of a commutative ring](../../ideals-and-ideal-operations/jacobson-radical-unit-characterization.md)

## Proof depends on

- [Maximal ideal of a commutative ring](../../ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [Extension and contraction of ideals along a ring homomorphism](../../ideals-and-ideal-operations/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)
- [Intersecting ideals that avoid finitely many regular elements](avoidance.md)
- [Localization inside the total ring of fractions](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-in-the-total-ring-of-fractions.md), for the principal localization inside $K$.
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Every proper ideal of a commutative ring lies in a maximal ideal](../../ideals-and-ideal-operations/prime-ideals-and-radicals/proper-ideal-in-maximal-ideal.md), applied in $D[t]$.
- [A nonzero ideal of an overring meets the original domain nontrivially](nonzero-contraction-from-an-overring.md), for the intersection of the chosen maximal ideals of the overring.

## Expansion

Write $t=a/b$ with $a,b\in D$ and $b\ne 0$. For a maximal ideal $M$ of $D$ avoiding $b$, use prime correspondence for the proper extension $MD[1/b]$ and its contraction $M$. Compare $MD[t]$ with $MD[1/b]$ inside $K$ to show that $MD[t]$ is proper. Then choose a maximal ideal $P$ of $D[t]$ containing $MD[t]$ and check that $P\cap D=M$.

## Sources

- Robert W. Gilmer, Jr., [*The pseudo-radical of a commutative ring*](https://msp.org/pjm/1966/19-2/pjm-v19-n2-p10-s.pdf), Pacific Journal of Mathematics **19**, no. 2 (1966), 275–284, §4, Theorem 4 and proof, p. 282.
