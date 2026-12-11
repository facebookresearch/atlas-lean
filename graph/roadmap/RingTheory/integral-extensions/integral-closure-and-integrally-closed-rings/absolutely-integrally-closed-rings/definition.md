# Absolutely integrally closed ring

A commutative ring $A$ with identity is **absolutely integrally closed** if every monic polynomial in $A[T]$ factors in $A[T]$ as a product of monic linear polynomials. In coordinates, for each $n\geq 1$ and each choice of $a_0,\ldots,a_{n-1}\in A$ there must exist $r_1,\ldots,r_n\in A$ such that

$$T^n+\sum_{i=0}^{n-1}a_iT^i=\prod_{j=1}^{n}(T-r_j).$$

For $n=0$ the empty product is $1$. The factors are not required to be distinct or uniquely determined.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None; this is a definition.

## Expansion

The local prerequisites still needed are monic polynomials, linear factors and finite factorization in the coefficient ring.

## Related results

- [Splitting over the coefficient semiring](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/splitting.md)

## Sources

- The Stacks Project, *More on Algebra*, section “Absolute integral closure,” [Tag 0DCL](https://stacks.math.columbia.edu/tag/0DCL), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex), definition and the warning immediately following it.
- Matthé van der Lee, [*Absolute integral closures of commutative rings*](https://arxiv.org/pdf/2212.06738v1), arXiv:2212.06738v1 (2022), §1, pp. 1–2, ring property and monic linear factors; no uniqueness is imposed.
