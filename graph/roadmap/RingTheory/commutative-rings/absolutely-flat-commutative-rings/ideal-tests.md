# Ideal tests for absolute flatness

For a commutative ring $R$ with identity, the following conditions are equivalent:

1. $R$ is absolutely flat.
2. Each finitely generated ideal $I$ has a complementary $R$-submodule $J$ in $R$, so $R=I\oplus J$.
3. $I^2=I$ for each finitely generated ideal $I$ of $R$.
4. $(x)^2=(x)$ for each $x\in R$.

The square in these tests is an ideal product; the last condition does not ask that $x^2=x$.

## Depends on

- [Sum, intersection and product of two ideals](../operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Absolutely flat commutative ring](definition.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../ideal.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Submodule](../../../Algebra/modules/submodule.md)

## Proof depends on

- [Idempotent generators of finitely generated ideals](../pure-ideals-and-finitely-generated-idempotent-id/idempotent-generator.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../modules/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md)
- [Ideal of a ring](../ideal.md)
- [Elementwise criterion for pure ideals](../pure-ideals-and-finitely-generated-idempotent-id/pure-iff-forall-exists-eq-mul.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Quotient ring of a commutative ring by an ideal](../quotient-ring.md)

## Expansion

- Define an ideal $I$ of $R$ to be a *direct summand* of $R$ if it has a *complementary submodule*, that is, an $R$-submodule $J$ of $R$ with $I\cap J=0$ and $I+J=R$ (used without definition in Altman and Kleiman, 2013, Exercise (10.8)(5), p. 61).
- Prove that a finitely generated ideal $I$ with $R/I$ flat over $R$ is a direct summand of $R$ (Altman and Kleiman, 2013, solution of Exercise (10.8), p. 192).
- Prove that a finitely generated ideal $I$ is a direct summand of $R$ exactly when $I^2=I$ (Altman and Kleiman, 2013, solution of Exercise (10.8), p. 192).
- Prove that if $(x)^2=(x)$ for every $x\in R$, then $I^2=I$ for every finitely generated ideal $I$ (Altman and Kleiman, 2013, solution of Exercise (10.9), p. 192).
- Prove that if every finitely generated ideal $I$ is a direct summand of $R$, then for every $R$-module $M$ the multiplication map $I\otimes_RM\to IM$ is injective (Altman and Kleiman, 2013, solution of Exercise (10.9), p. 192).

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercises (10.8)–(10.9), p. 61, and the solution of (10.9), p. 192.
