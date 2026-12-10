# Integral dependence over an ideal

Let $\varphi:R\to S$ be a unital homomorphism of commutative rings and let $I$ be an
ideal of $R$. An element $x\in S$ is **integral over $I$** if for some $n\geq1$ one can
choose $a_j\in I^j$ for $1\leq j\leq n$ so that

$$ x^n+\varphi(a_1)x^{n-1}+\cdots+\varphi(a_n)=0. $$

For $S=R$ with the identity map, the set of all such elements is the **integral closure**
$\overline I$ of $I$ in $R$. The ideal $I$ is **integrally closed** if $I=\overline I$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Sources

- The Stacks Project Authors, [Tag 00H2](https://stacks.math.columbia.edu/tag/00H2), definition and the paragraph immediately following it; [versioned text](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L8347-L8362).
- I. Swanson and C. Huneke, [*Integral Closure of Ideals, Rings, and Modules*](https://www.math.purdue.edu/~iswanso/book/SwansonHuneke.pdf), London Mathematical Society Lecture Note Series 336, author-hosted PDF of July 5, 2024, Definition 1.1.1, p. 2, for the identity map.
