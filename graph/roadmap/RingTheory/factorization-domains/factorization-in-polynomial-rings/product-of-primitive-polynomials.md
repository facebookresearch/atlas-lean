# Gauss's lemma: a product of primitive polynomials is primitive

Let $R$ be a commutative ring with a normalized gcd structure: multiplication by a nonzero element is cancellable, and each pair has a chosen greatest common divisor and least common multiple, both in the chosen normal form for associates. Suppose $p,q\in R[X]$ are primitive, meaning that a constant which divides either polynomial must be a unit of $R$. Then $pq$ is primitive. There is no nontriviality or unique factorization assumption on $R$.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (March 23, 2020), §4, Proposition 4.6, p. 16: the product theorem over a unique factorization domain, not the general normalized-gcd statement.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 9, item 9.20, p. 118: the result for polynomials over a unique factorization domain.
- Pinned formal statement: [Polynomial.IsPrimitive.mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Content.lean#L370 "Polynomial.IsPrimitive.mul").
