# Gauss's lemma: a product of primitive polynomials is primitive

Let $A$ be a unique factorization domain. If $f, g \in A[X]$ are [primitive polynomials](primitive-polynomial.md), then their product $fg$ is primitive.

## Depends on

- [Primitive polynomial over a unique factorization domain](primitive-polynomial.md)

## Remarks

- Mathlib proves this more generally for polynomials over a commutative ring with a normalized gcd structure, with primitivity in the sense of its own definition ([Polynomial.IsPrimitive.mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Content.lean#L370 "Polynomial.IsPrimitive.mul")).

## Sources

- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 23 March 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 4 (Unique factorization), Proposition 4.6, p. 16; the sentence after it, p. 17, calls this and Proposition 4.5 Gauss's lemma.
- J. S. Milne, *Fields and Galois Theory*, version 5.10, September 2022, https://www.jmilne.org/math/CourseNotes/FT.pdf, Chapter 9, subsection "Gauss's lemma", item 9.20, p. 118, for polynomials in $R[T]$ over a unique factorization domain $R$.
