# Adding two ideals at which a ring is Henselian

Suppose $A$ is a commutative ring with identity and $I,J$ are ideals of $A$. If $A$ is Henselian at $I$ and also at $J$, then $A$ is Henselian at their sum $I+J$.

## Depends on

- [A ring Henselian at an ideal](henselian-at-an-ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)

## Proof depends on

- [A Henselian pair ascends along an integral ring map](integral-extension.md)
- [Testing Henselianity in two stages for nested ideals](nested-ideals.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)
- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../integral-extensions/integral-extension.md)

## Expansion

The quotient map $A\to A/I$ is integral and extends $J$ to $(I+J)/I$; this is the input needed to pass from integral ascent to the nested-ideal criterion (Stacks, proof of Lemma 15.11.10). A statement page for the ideal sum is linked below.

## Related results

- [Sum, intersection and product of two ideals](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Extension and contraction of ideals along a ring homomorphism](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)

## Sources

- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 15.11.10, Tag 0G1R](https://stacks.math.columbia.edu/tag/0G1R), the implication for a sum of two ideals.
