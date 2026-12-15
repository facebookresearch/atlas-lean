# Quotient of a finitely presented module by a finite submodule is finitely presented

Let $R$ be a [commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) and let $0 \to M_1 \to M_2 \to M_3 \to 0$ be a [short exact sequence](../../../Algebra/modules/exact-sequence-groups.md) of $R$-[modules](../../../Algebra/modules/module.md). If $M_2$ is [finitely presented](finite-presentation.md) and $M_1$ is [finitely generated](../finitely-generated-module.md), then $M_3$ is finitely presented.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Exact pair of maps and exact sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)
- [Finitely generated module](../finitely-generated-module.md)
- [Finite presentation of a module](finite-presentation.md)

## Proof depends on

None.

## Expansion

- Prove that for natural numbers $m$, $n$ and $k$, a presentation $R^{\oplus m} \to R^{\oplus n} \to M_2 \to 0$ and a surjection $R^{\oplus k} \to M_1$, there is a map $R^{\oplus k} \to R^{\oplus n}$ whose composite with $R^{\oplus n} \to M_2$ equals the composite $R^{\oplus k} \to M_1 \to M_2$ (The Stacks Project, Lemma 10.5.2, Tag 07JX).

## Sources

- The Stacks Project, *Algebra*, [Tag 0519](https://stacks.math.columbia.edu/tag/0519), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Lemma 10.5.3 part (4) and its proof.
