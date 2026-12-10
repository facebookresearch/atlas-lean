# Primitive polynomial over a unique factorization domain

Let $A$ be a unique factorization domain. A polynomial $f = a_0 + a_1 X + \dots + a_m X^m$ in $A[X]$ is *primitive* if $f \ne 0$ and every element of $A$ that divides all of the coefficients $a_0, a_1, \dots, a_m$ is a unit of $A$.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Remarks

- Mathlib defines primitivity for a polynomial $p$ over an arbitrary commutative semiring $R$: $p$ is primitive when every $r \in R$ such that the constant polynomial $r$ divides $p$ is a unit of $R$ ([Polynomial.IsPrimitive](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Content.lean#L42 "Polynomial.IsPrimitive")).

## Sources

- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 23 March 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 4 (Unique factorization), p. 16, the definition of a primitive polynomial between Proposition 4.5 and Proposition 4.6.
- J. S. Milne, *Fields and Galois Theory*, version 5.10, September 2022, https://www.jmilne.org/math/CourseNotes/FT.pdf, Chapter 9, subsection "Gauss's lemma", p. 118, which gives the same definition for a polynomial ring $R[T]$ over a unique factorization domain $R$ without the condition $f \ne 0$.
