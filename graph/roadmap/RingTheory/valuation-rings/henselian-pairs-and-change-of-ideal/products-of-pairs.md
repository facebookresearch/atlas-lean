# Henselianity of a product of pairs is tested componentwise

For each member $s$ of a set $S$, let $A_s$ be a commutative ring with identity and $I_s\subseteq A_s$ an ideal. Put $A=\prod_{s\in S}A_s$ and $I=\prod_{s\in S}I_s$, the ideal of tuples whose $s$th entry belongs to $I_s$ for every $s$. Then $(A,I)$ is Henselian if and only if every $(A_s,I_s)$ is Henselian. The index set need not be finite.

## Depends on

- [A ring Henselian at an ideal](henselian-at-an-ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)

## Proof depends on

- [A Henselian pair ascends along an integral ring map](integral-extension.md)
- [Units characterization of the Jacobson radical of a commutative ring](../../commutative-rings/jacobson-radical-unit-characterization.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../integral-extensions/integral-extension.md)

## Expansion

For the forward direction one needs the integral coordinate projections. For the reverse direction the proof needs componentwise detection of units, the quotient of a product by the product ideal, and coefficientwise assembly of lifted coprime monic factors of fixed degrees using the factorization criterion for a general pair (Stacks, proof of Lemma 15.11.11 and Definition 15.11.1). A finite-product theorem alone does not supply the arbitrary-product construction.

## Related results

- [Simple roots and coprime factorizations as tests for Henselianity](https://github.com/facebookresearch/atlas-lean/blob/7d261e516b10536593081f929b9b5e7c861cba2c/graph/roadmap/RingTheory/valuation-rings/henselian-local-ring-criteria/polynomial-lifting-criteria.md)

## Sources

- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 15.11.11, Tag 0ATD](https://stacks.math.columbia.edu/tag/0ATD), for products indexed by an arbitrary set.
