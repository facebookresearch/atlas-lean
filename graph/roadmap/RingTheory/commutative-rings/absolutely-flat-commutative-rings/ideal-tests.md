# Ideal tests for absolute flatness

For a commutative ring $R$ with identity, the following conditions are equivalent:

1. $R$ is absolutely flat.
2. Each finitely generated ideal $I$ has a complementary $R$-submodule $J$ in $R$, so $R=I\oplus J$.
3. $I^2=I$ for each finitely generated ideal $I$ of $R$.
4. $(x)^2=(x)$ for each $x\in R$.

The square in these tests is an ideal product; the last condition does not ask that $x^2=x$.

## Depends on

- [Sum, intersection and product of two ideals](../ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Absolutely flat commutative ring](definition.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../ideals-and-ideal-operations/ideal.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Submodule](../../../Algebra/modules/submodule.md)

## Proof depends on

- [Ideal criterion for flatness of a module over a commutative ring](../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md)
- [Ideal of a ring](../ideals-and-ideal-operations/ideal.md)
- [Elementwise criterion for pure ideals](../pure-ideals-and-finitely-generated-idempotent-id/pure-iff-forall-exists-eq-mul.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Quotient ring of a commutative ring by an ideal](../ideals-and-ideal-operations/quotient-ring.md)

## Expansion

Condition (2) uses [complementary submodules](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Disjoint.lean#L312 "IsCompl") of the regular module. For condition (4), the [product of principal ideals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L413 "Ideal.span_singleton_mul_span_singleton") specializes to $(x)^2=(x^2)$.

The proof in Altman–Kleiman (10.9), p. 192, uses (10.8) on direct-summand ideals and (9.26) on testing flatness. The graph still needs the comparison between the splitting of a finite ideal and flatness of its quotient in that proof.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercises (10.8)–(10.9), p. 61, and the solution of (10.9), p. 192.
