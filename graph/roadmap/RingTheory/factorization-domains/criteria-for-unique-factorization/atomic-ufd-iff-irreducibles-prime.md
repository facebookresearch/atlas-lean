# An atomic domain is a UFD if and only if every irreducible is prime

Let $R$ be an [integral domain](../../../Algebra/rings-and-fields/domain.md) that is atomic: each nonzero element of $R$ that is not a [unit](../../../GroupTheory/semigroups-and-monoids/ring-unit.md) can be written as a finite product of [irreducible](../../../Algebra/divisibility-and-gcd/irreducible-elements.md) elements. Call $x,y\in R$ associates when $x=uy$ for some unit $u$. $R$ is a UFD when, in addition, any two such factorizations $x_1\cdots x_n=y_1\cdots y_m$ ($n,m\ge1$, all factors irreducible) have $n=m$ and can be reordered so that $x_i$ and $y_i$ are associates for each $i$. For such an atomic $R$, unique factorization holds exactly when each irreducible element of $R$ is [prime](../../../Algebra/divisibility-and-gcd/prime-elements.md).

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Prime elements in a commutative monoid with zero](../../../Algebra/divisibility-and-gcd/prime-elements.md)
- [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

None.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 034T](https://stacks.math.columbia.edu/tag/034T), Lemma 10.120.5 and proof.
