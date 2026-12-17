# Units in a Hurwitz series ring

Let $R$ be a commutative ring with identity and let $a=(a_0,a_1,\ldots)\in H(R)$. The sequence $a$ is invertible for Hurwitz multiplication if and only if $a_0$ is a unit of $R$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The Hurwitz series algebra on sequences](the-sequence-algebra.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [Coefficients of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/coeff-binomial-product.md)
- [Constant coefficient of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/constant-coeff-binomial-product.md)
- [The Hurwitz series algebra on sequences](the-sequence-algebra.md)

## Expansion

- Expand the Hurwitz product coefficient by coefficient. The identity $a\star b=(1,0,0,\ldots)$ is equivalent to $a_0b_0=1$ and $\sum_{h=0}^{n}\binom nh a_hb_{n-h}=0$ for every $n\ge1$.
- For a unit $a_0$, set $b_0=a_0^{-1}$. Isolating the term $a_0b_n$ gives the recurrence $b_n=-a_0^{-1}\sum_{h=1}^{n}\binom nh a_hb_{n-h}$ for $n\ge1$ (compare the recurrence following Proposition 1 in Barbero, Cerruti and Murru, 2018, arXiv:1710.05665v1, §1, p. 2). It uses only earlier coefficients, and substitution cancels every positive-degree coefficient. This constructs an inverse.

## Sources

- S. Barbero, U. Cerruti and N. Murru, [*Some combinatorial properties of the Hurwitz series ring*](https://arxiv.org/pdf/1710.05665v1), *Ricerche di Matematica* **67** (2018), 491–507, DOI `10.1007/s11587-017-0336-x`. Locators in arXiv:1710.05665v1: §1, Proposition 1 and the recurrence immediately following it, p. 2.
