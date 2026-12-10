# Gauss's lemma: a factorization over the field of fractions gives one over the ring

Let $A$ be a unique factorization domain with field of fractions $F$, and let $f \in A[X]$. If $f = gh$ for two nonconstant polynomials $g, h \in F[X]$, then $f = g'h'$ for two nonconstant polynomials $g', h' \in A[X]$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)

## Remarks

The source's claims beyond the statement above. Milne (A Primer of Commutative Algebra, p. 16, after the proof of Proposition 4.5) writes: "The proof shows that every factorization $f = gh$ in $F[X]$ of an element $f$ of $A[X]$ arises from a factorization $f = (cg)(c^{-1}h)$ in $A[X]$ with $c \in F$."

## Sources

- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 23 March 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 4 (Unique factorization), Proposition 4.5, p. 16.
- J. S. Milne, *Fields and Galois Theory*, version 5.10, September 2022, https://www.jmilne.org/math/CourseNotes/FT.pdf, Chapter 9, subsection "Gauss's lemma", item 9.22, p. 118, the same statement for $R[T]$ over a unique factorization domain $R$; and Chapter 1, Proposition 1.13 (Gauss's Lemma), p. 12, the case $A = \mathbb{Z}$.
