# Primitive polynomial

Let $R$ be a commutative semiring with identity, and let $p\in R[X]$. The polynomial $p$ is **primitive** if every $r\in R$ for which the constant polynomial $r$ divides $p$ in $R[X]$ is a unit in $R$. This definition does not assume $p\ne0$.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (March 23, 2020), §4, p. 16, between Propositions 4.5 and 4.6: for a nonzero polynomial over a unique factorization domain, using common divisors of its coefficients. The source does not give the general semiring definition.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 9, subsection on Gauss’s lemma, p. 118: the coefficient-divisor definition over a unique factorization domain, without an explicit nonzero-polynomial hypothesis.
- Pinned formal definition: [Polynomial.IsPrimitive](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Content.lean#L42 "Polynomial.IsPrimitive").
