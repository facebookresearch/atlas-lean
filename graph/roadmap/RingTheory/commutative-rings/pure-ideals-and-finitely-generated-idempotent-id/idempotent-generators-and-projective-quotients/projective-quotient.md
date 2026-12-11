# When a cyclic quotient is projective

Let $I$ be any ideal in a commutative ring $R$ with identity. Regard $R/I$ as an $R$-module by the quotient map. The following conditions are equivalent:

1. The module $R/I$ is projective over $R$.
2. The module $R/I$ is flat over $R$ and $I$ is finitely generated.
3. A finite set generates $I$, and $I^2=I$ as ideals.
4. There is an element $e\in R$ with $e^2=e$ and $I=Re$.
5. The ideal $I$ is a direct summand of $R$ as an $R$-module: there is a submodule $J$ with $R=I+J$ and $I\cap J=0$.

Projective means that module maps out of $R/I$ lift across surjective $R$-linear maps. In the flatness test, tensoring with $R/I$ preserves injections. Finite generation in conditions 2 and 3 is a condition on the ideal, not on the cyclic quotient; it is not assumed at the outset.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../quotient-ring.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md), for the quotient considered as a module.
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Submodule](../../../../Algebra/modules/submodule.md), applied to complementary submodules of the regular module $R$.
- [Ideal criterion for flatness of a module over a commutative ring](../../../modules/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md), for flatness of the quotient as an $R$-module.
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md), for the characterization of projectives as summands of free modules in (5.23).

## Proof depends on

- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md), for the sequence formed by $I$, $R$ and $R/I$.
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md), since $R$ is free on one generator as a module over itself.
- [Elementwise criterion for pure ideals](../pure-iff-forall-exists-eq-mul.md), for the flat-quotient condition: each $x\in I$ satisfies $x=xy$ for some $y\in I$, hence belongs to $I^2$.
- [The unique idempotent generating a finitely generated ideal equal to its square](unique-generator.md), using only existence of the idempotent generator.
- [Product decompositions and idempotents](../../../ideals-and-constructions/products-of-rings-and-fields/ring-product-iff-nontrivial-idempotent.md), for the complementary factors in the nontrivial idempotent case; the endpoint ideals require no nontrivial factors.

## Expansion

Supply the projective lifting and splitting criteria (5.9), (5.23), and the implication from projectivity to flatness (9.7). A splitting of the quotient map gives a projection of $R$ onto $I$, so the image of $1$ generates $I$. For the reverse direction use (1.13): the idempotents $e$ and $1-e$ give complementary summands, identifying the quotient with a summand of the free module $R$.

## Related results

- [A finitely generated idempotent ideal has flat quotient](https://github.com/facebookresearch/atlas-lean/blob/dd859d061fc01e5e9f568411f0b8a458bd32642a/graph/roadmap/RingTheory/commutative-rings/pure-ideals-and-finitely-generated-idempotent-id/finite-idempotent-ideal.md), for the implication from finite generation and $I^2=I$ to flatness.
- [A pure ideal equals its square](https://github.com/facebookresearch/atlas-lean/blob/dd859d061fc01e5e9f568411f0b8a458bd32642a/graph/roadmap/RingTheory/commutative-rings/pure-ideals-and-finitely-generated-idempotent-id/square-of-a-pure-ideal.md), for the converse implication to $I^2=I$ without a finiteness assumption.
- [Idempotent generators of finitely generated ideals](https://github.com/facebookresearch/atlas-lean/blob/dd859d061fc01e5e9f568411f0b8a458bd32642a/graph/roadmap/RingTheory/commutative-rings/pure-ideals-and-finitely-generated-idempotent-id/idempotent-generator.md)
- [Ideal tests for absolute flatness](https://github.com/facebookresearch/atlas-lean/blob/68fa94c6e4b9d73563eaddc9a0f41ea6781609bb/graph/roadmap/RingTheory/commutative-rings/absolutely-flat-commutative-rings/ideal-tests.md), for a criterion testing all finitely generated ideals of the ring rather than one quotient.

## Sources

- These five equivalent conditions are posed as an exercise in Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013 version, Exercise (10.8), p. 61; solution p. 192. For the projectivity and splitting criteria used in the solution, see (5.9) and (5.23).
