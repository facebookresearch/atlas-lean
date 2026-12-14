# Restricted short exact sequence on a submodule of the middle term

Let $R$ be a [commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md), and let $0\to L\to M\to N\to0$ be a short [exact sequence](../../../Algebra/modules/exact-sequence-groups.md) of [modules](../../../Algebra/modules/module.md) over $R$, with $i: L\to M$ and $p: M\to N$ [linear maps](../../../Algebra/modules/linear-map.md). Let $M'$ be a [submodule](../../../Algebra/modules/submodule.md) of $M$, and write $i^{-1}(M')$ for the inverse image of $M'$ in $L$ and $p(M')$ for the image of $M'$ in $N$. Then the restrictions form a short exact sequence $0\to i^{-1}(M')\to M'\to p(M')\to0$. This includes the cases where $M'$ is the zero submodule and where $L$, $M$ or $N$ is zero.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Exact pair of maps and exact sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)
- [Submodule](../../../Algebra/modules/submodule.md)

## Expansion

Prove that $i^{-1}(M')$ is a submodule of $L$, that $p(M')$ is a submodule of $N$, and that the restricted maps give a short exact sequence $0\to i^{-1}(M')\to M'\to p(M')\to0$.

## Sources

- The Stacks Project, *Algebra*, [Tag 05CW](https://stacks.math.columbia.edu/tag/05CW), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, proof of Lemma 10.90.3 (4).
