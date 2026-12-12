# The Henselian pair condition depends only on the radical of the ideal

Let $I$ and $J$ be ideals in a commutative ring $A$ with identity. If $\sqrt I=\sqrt J$, then $(A,I)$ is Henselian if and only if $(A,J)$ is Henselian. Equality of radicals means here that the same prime ideals of $A$ contain $I$ and $J$.

## Depends on

- [A ring Henselian at an ideal](henselian-at-an-ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Radical of an ideal](../../commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../../commutative-rings/products-and-powers-of-ideals/radical-intersection-primes.md)

## Proof depends on

- [Testing a Henselian pair on idempotents in integral algebras](integral-algebra-idempotent-test.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../../commutative-rings/products-and-powers-of-ideals/radical-intersection-primes.md)
- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../integral-extensions/integral-extension.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)
- [Product decompositions and idempotents](../../ideals-and-constructions/products-of-rings-and-fields/ring-product-iff-nontrivial-idempotent.md)

## Expansion

The proof needs preservation of the common vanishing set on extending the ideals to an integral algebra, and the bijection between idempotents and clopen subsets of its quotient spectra (Stacks, proof of Lemma 15.11.7 and [Algebra, Lemma 10.21.3](https://stacks.math.columbia.edu/tag/00EE)).

## Related results

- [Extension and contraction of ideals along a ring homomorphism](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)
- [Idempotents and clopen subsets of the prime spectrum](https://github.com/facebookresearch/atlas-lean/blob/7e270bd7a3851ef00b5001d61a42df8540f42901/graph/roadmap/RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-clopen-subsets.md)

## Sources

- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 15.11.7, Tag 09XJ](https://stacks.math.columbia.edu/tag/09XJ), stated using equality of the two closed subsets of the prime spectrum.
