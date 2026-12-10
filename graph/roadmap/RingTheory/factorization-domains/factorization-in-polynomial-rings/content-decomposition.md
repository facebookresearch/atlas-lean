# Every polynomial over the field of fractions is a constant times a primitive polynomial

Let $A$ be a unique factorization domain with field of fractions $F$, and regard $A[X]$ as a subring of $F[X]$. Every $f \in F[X]$ can be written as $f = c \cdot f_1$ with $c \in F$ and $f_1 \in A[X]$ a primitive polynomial. The constant $c$ is determined by $f$ up to multiplication by a unit of $A$: if also $f = c' \cdot f_1'$ with $c' \in F$ and $f_1' \in A[X]$ primitive, then $c' = uc$ for some unit $u$ of $A$. Moreover $f$ lies in $A[X]$ if and only if $c$ lies in $A$.

## Depends on

- [Primitive polynomial over a unique factorization domain](primitive-polynomial.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Subring containing the identity](../../../Algebra/rings-and-fields/subring-with-identity.md)

## Remarks

- Mathlib states a decomposition of this kind for polynomials with coefficients in the ring itself, over a commutative ring $R$ with a normalized gcd structure: every $p \in R[X]$ is the constant polynomial with value the content of $p$, the gcd of its coefficients, times the primitive part of $p$ ([Polynomial.eq_C_content_mul_primPart](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Content.lean#L228 "Polynomial.eq_C_content_mul_primPart")), and the primitive part is primitive ([Polynomial.isPrimitive_primPart](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Content.lean#L236 "Polynomial.isPrimitive_primPart")).

## Sources

- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 23 March 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 4 (Unique factorization), p. 16, the paragraph between Proposition 4.5 and Proposition 4.6, which states the decomposition, that the constant is well defined up to a unit, and that $f \in A[X]$ exactly when the constant lies in $A$.
- J. S. Milne, *Fields and Galois Theory*, version 5.10, September 2022, https://www.jmilne.org/math/CourseNotes/FT.pdf, Chapter 9, subsection "Gauss's lemma", p. 118, the opening paragraph, which states the same three facts for a unique factorization domain $R$ with field of fractions $Q$.
