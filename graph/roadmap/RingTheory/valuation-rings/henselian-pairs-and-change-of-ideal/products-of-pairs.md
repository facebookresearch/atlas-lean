# Henselianity of a product of pairs is tested componentwise

For each member $s$ of a set $S$, let $A_s$ be a commutative ring with identity and $I_s\subseteq A_s$ an ideal. Put $A=\prod_{s\in S}A_s$ and $I=\prod_{s\in S}I_s$, the ideal of tuples whose $s$th entry belongs to $I_s$ for every $s$. Then $(A,I)$ is Henselian if and only if every $(A_s,I_s)$ is Henselian. The index set need not be finite.

## Depends on

- [A ring Henselian at an ideal](henselian-at-an-ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [A Henselian pair ascends along an integral ring map](integral-extension.md)
- [Units characterization of the Jacobson radical of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/jacobson-radical-unit-characterization.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../integral-extensions/integral-extension.md)
- [Coprime monic factorizations lift in products of Henselian pairs](lifting-monic-factorizations-in-products.md)

## Expansion


The factorization-lifting lemma isolates the polynomial step in the converse: the prescribed monic factors give uniform degree bounds for assembling the coordinate lifts. The remaining work is to justify the quotient identification, obtain Jacobson-radical containment from coordinatewise units, and justify integrality of the coordinate projections for the forward direction.

## Related results

- [Simple roots and coprime factorizations as tests for Henselianity](../henselian-local-ring-criteria/polynomial-lifting-criteria.md)

## Sources

- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 15.11.11, Tag 0ATD](https://stacks.math.columbia.edu/tag/0ATD), for products indexed by an arbitrary set.
