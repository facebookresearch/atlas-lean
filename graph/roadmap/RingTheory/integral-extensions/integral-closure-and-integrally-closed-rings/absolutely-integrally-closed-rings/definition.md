# Absolutely integrally closed ring

A commutative ring $A$ with identity is **absolutely integrally closed** if every monic polynomial in $A[T]$ factors in $A[T]$ as a product of monic linear polynomials. In coordinates, for each $n\geq 1$ and each choice of $a_0,\ldots,a_{n-1}\in A$ there must exist $r_1,\ldots,r_n\in A$ such that

$$T^n+\sum_{i=0}^{n-1}a_iT^i=\prod_{j=1}^{n}(T-r_j).$$

For $n=0$ the empty product is $1$. The factors are not required to be distinct or uniquely determined.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Monicity over a semiring](../../../../Algebra/polynomials/reciprocal-0-1-polynomials/littlewood-divisors-with-newman-multiples/monic-over-a-semiring.md)
- [A product of linear factors indexed by a multiset](linear-factor-product.md)

## Proof depends on

None; this is a definition.

## Related results

- [Polynomials splitting into linear factors](../../../../Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/README.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (2022), Chapter 5, p. 79, after Remark 5.37(b), for the coefficient and product notation for a split monic polynomial.
- The Stacks Project, *More on Algebra*, section “Absolute integral closure,” [Tag 0DCL](https://stacks.math.columbia.edu/tag/0DCL), definition and the warning immediately following it. Separate file citation: `more-algebra.tex`, revision `58aa52616ac4dd2abbe09658e4f090f126371076` (not read; unverified).
- Matthé van der Lee, [*Absolute integral closures of commutative rings*](https://arxiv.org/pdf/2212.06738v1), arXiv:2212.06738v1 (2022), §1, pp. 1–2, ring property and monic linear factors; no uniqueness is imposed.
