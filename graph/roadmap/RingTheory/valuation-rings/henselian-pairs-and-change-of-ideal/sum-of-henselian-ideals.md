# Adding two ideals at which a ring is Henselian

Suppose $A$ is a commutative ring with identity and $I,J$ are ideals of $A$. If $A$ is Henselian at $I$ and also at $J$, then $A$ is Henselian at their sum $I+J$.

## Depends on

- [Sum, intersection and product of two ideals](../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [A ring Henselian at an ideal](henselian-at-an-ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [A Henselian pair ascends along an integral ring map](integral-extension.md)
- [Testing Henselianity in two stages for nested ideals](nested-ideals.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../integral-extensions/integral-extension.md)
- [Henselianity of the quotient pair for a sum of ideals](henselian-quotient-pair-for-a-sum-of-ideals.md)

## Expansion


The quotient-pair lemma gives Henselianity of $(A/I,(I+J)/I)$ by integral ascent from $(A,J)$. The remaining dependency is the nested-ideal criterion for $I\subseteq I+J$, which combines Henselianity at $I$ with Henselianity of this quotient pair (Stacks Project, proof of Lemma 15.11.10).

## Related results

- [Extension and contraction of ideals along a ring homomorphism](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)

## Sources

- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 15.11.10, Tag 0G1R](https://stacks.math.columbia.edu/tag/0G1R), the implication for a sum of two ideals.
