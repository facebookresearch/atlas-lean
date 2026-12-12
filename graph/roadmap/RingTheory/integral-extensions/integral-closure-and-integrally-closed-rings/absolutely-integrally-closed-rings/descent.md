# Recovering absolute integral closedness from a localization

Let $A$ be a commutative ring with identity and let $S$ be a multiplicatively closed subset of its non-zero-divisors. Regard $A$ as a subring of $S^{-1}A$. Suppose that $S^{-1}A$ is absolutely integrally closed and that $A$ is integrally closed in $S^{-1}A$: every element of the localization satisfying a monic polynomial over $A$ lies in $A$. Then $A$ is absolutely integrally closed.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Absolutely integrally closed ring](definition.md)
- [Non-zero-divisor](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/is-non-zero-divisor.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [The elements integral over a commutative ring form a subalgebra](../../algebraic-integers-ring.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-ideals-and-submodules/localization-prime-correspondence.md)

## Proof depends on

- [A root test for absolute integral closedness](root-test.md)
- [The elements integral over a commutative ring form a subalgebra](../../algebraic-integers-ring.md)

## Expansion

One still needs the embedding into the localization at regular elements and compatibility of evaluating a monic polynomial with that embedding.

## Related results

- [The factor theorem for a linear polynomial](https://github.com/facebookresearch/atlas-lean/blob/2927f7ac04e896c75318a8f8ec0f34e4b10d1f75/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/factor-theorem.md)

## Sources

- The Stacks Project, *More on Algebra*, section “Absolute integral closure,” [Tag 0DCP](https://stacks.math.columbia.edu/tag/0DCP), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex), descent along a localization at non-zero-divisors.
- Rankeya Datta, [*Polygons in Quadratically Closed Rings and Properties of n-adically Closed Rings*](https://arxiv.org/pdf/1209.2220v1), arXiv:1209.2220v1 (2012), §6, proof of Lemma 6.14, p. 9, for bringing a root integral over a relatively integrally closed subring back into that subring.
