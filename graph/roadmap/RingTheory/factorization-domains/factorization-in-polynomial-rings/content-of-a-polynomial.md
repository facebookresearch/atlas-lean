# Content of a polynomial over the field of fractions of a unique factorization domain

Let $A$ be a unique factorization domain with field of fractions $F$, and let $f \in F[X]$. A *content* of $f$ is an element $c(f) \in F$ such that $f = c(f) \cdot f_1$ for some [primitive polynomial](primitive-polynomial.md) $f_1 \in A[X]$. Such an element exists and is determined by $f$ up to multiplication by a unit of $A$ ([every polynomial over the field of fractions is a constant times a primitive polynomial](content-decomposition.md)), so one speaks of *the* content of $f$, an equation between contents being read up to such a unit.

## Depends on

- [Primitive polynomial over a unique factorization domain](primitive-polynomial.md)
- [Every polynomial over the field of fractions is a constant times a primitive polynomial](content-decomposition.md)
- [Field](../../../Algebra/rings-and-fields/field.md)

## Remarks

- Mathlib defines the content of a polynomial $p \in R[X]$, for a commutative ring $R$ with a normalized gcd structure, as the gcd of the coefficients of $p$, an element of $R$ ([Polynomial.content](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Content.lean#L87 "Polynomial.content")).

## Sources

- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 23 March 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 4 (Unique factorization), p. 16, the paragraph between Proposition 4.5 and Proposition 4.6, which names the constant $c(f)$ the content of $f$.
- J. S. Milne, *Fields and Galois Theory*, version 5.10, September 2022, https://www.jmilne.org/math/CourseNotes/FT.pdf, Chapter 9, subsection "Gauss's lemma", p. 118, which uses the same notation $c(f)$ without naming it.
