# Testing Henselianity in two stages for nested ideals

Let $A$ be a commutative ring with identity and $I\subseteq J$ ideals of $A$. Write $J/I$ for the image of $J$ in $A/I$. Then $(A,J)$ is Henselian if and only if **both** $(A,I)$ and $(A/I,J/I)$ are Henselian.

## Depends on

- [A ring Henselian at an ideal](henselian-at-an-ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)

## Proof depends on

- [Testing a Henselian pair on idempotents in integral algebras](integral-algebra-idempotent-test.md)
- [A Henselian pair ascends along an integral ring map](integral-extension.md)
- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../integral-extensions/integral-extension.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)

## Expansion

The two successive reductions in an integral test algebra must be identified with $B\to B/IB\to B/JB$. The proof needs quotient maps to be integral, integrality after passage to the quotient, and the iterated-quotient identification before it can compose or cancel the resulting bijections of idempotents (Stacks, proof of Lemma 15.11.9).

## Related results

- [Third isomorphism theorem for commutative rings](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/third-isomorphism-theorem-for-rings.md)
- [Extension and contraction of ideals along a ring homomorphism](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)

## Sources

- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 15.11.9, Tag 0DYD](https://stacks.math.columbia.edu/tag/0DYD), both directions for nested ideals.
