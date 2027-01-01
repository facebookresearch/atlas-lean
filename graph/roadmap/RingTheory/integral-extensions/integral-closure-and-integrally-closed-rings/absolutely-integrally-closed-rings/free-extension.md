# An absolutely integrally closed extension free over the base ring

Let $A$ be any commutative ring with identity. There exist a commutative $A$-algebra $B$ and an injective structure map $A\to B$ such that all three conditions hold:

1. $B$ is absolutely integrally closed.
2. $B$ is free as an $A$-module.
3. As an $A$-algebra, $B$ is a filtered colimit of $A$-algebras that are finite free as $A$-modules.

The finite-rank condition is on the algebras in the filtered system, not on $B$ itself.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Absolutely integrally closed ring](definition.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)

## Proof depends on


- [A root test for absolute integral closedness](root-test.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [The simultaneous root-adjunction algebra](simultaneous-root-adjunction.md)
- [The distinguished root in the simultaneous adjunction algebra](root-in-adjunction-algebra.md)
- [Monic polynomials in the root-adjunction colimit lift to one stage](root-adjunction-coefficients-at-one-stage.md)

## Expansion

Supply explicit free-module bases for the finite root-adjunction stages and establish their compatibility as roots are adjoined. Justify injectivity of the structure maps, freeness of each simultaneous adjunction over its input ring, and its expression as a filtered colimit of finite free algebras. Establish that the iterated colimit is free over the original base ring and is a filtered colimit of finite free algebras over that base.

## Related results

- [The ring of stage representatives in a filtered colimit](https://github.com/facebookresearch/atlas-lean/blob/df367f3bcfa625d8eb72448e1959f9d3403c83e8/graph/roadmap/Algebra/categories-of-algebraic-structures/rings-and-algebras/filtered-direct-limits-of-rings/ring-of-stage-representatives.md)
- [Multivariate polynomials over a commutative semiring](https://github.com/facebookresearch/atlas-lean/blob/af8911a76d44985706269e61c88ed8acae3cb2b1/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Sources

- The Stacks Project, *More on Algebra*, section “Absolute integral closure,” [Tag 0DCR](https://stacks.math.columbia.edu/tag/0DCR), three simultaneous conclusions and the iterated root-adjunction construction in the proof. Separate file citation: `more-algebra.tex`, revision `58aa52616ac4dd2abbe09658e4f090f126371076` (not read; unverified).
