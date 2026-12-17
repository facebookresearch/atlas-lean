# Integral dependence over an ideal

Let $\varphi:R\to S$ be a unital homomorphism of commutative rings and let $I$ be an
ideal of $R$. An element $x\in S$ is **integral over $I$** if for some $n\geq1$ one can
choose $a_0,\ldots,a_{n-1}\in R$ with $a_j\in I^{j+1}$ for $0\leq j\leq n-1$ so that

$$ x^n+\sum_{j=0}^{n-1}\varphi(a_j)\,x^{n-1-j}=0. $$

## Remarks

The source's claims beyond the statement above. For $S=R$ with the identity map, the set of all elements integral over $I$ is the integral closure $\overline I$ of $I$ in $R$, and $I$ is integrally closed if $I=\overline I$ (The Stacks project authors, 2026, Tag 00H2; Swanson and Huneke, 2006, Definition 1.1.1, p. 2).

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Sources

- The Stacks Project Authors, [Tag 00H2](https://stacks.math.columbia.edu/tag/00H2), definition and the paragraph immediately following it; revision `58aa52616ac4dd2abbe09658e4f090f126371076`. (not read; unverified)
- I. Swanson and C. Huneke, [*Integral Closure of Ideals, Rings, and Modules*](https://www.math.purdue.edu/~iswanso/book/SwansonHuneke.pdf), London Mathematical Society Lecture Note Series 336, author-hosted PDF of July 5, 2024, Definition 1.1.1, p. 2, for the identity map.
