# The numerator of a root divides the constant coefficient

Let $A$ be a unique factorization domain, $K$ its fraction field, and $p\in A[X]$. Suppose $x\in K$ is a root of $p$ after its coefficients are mapped to $K$. Write $x=a/b$ using its chosen reduced numerator $a\in A$ and denominator $0\ne b\in A$: all common divisors of $a$ and $b$ are units. Then $a$ divides $p(0)$ **in $A$**. Neither $x$ nor $p(0)$ is required to be nonzero, and the statement includes the zero polynomial.

## Related results

- [Rational root theorem](https://github.com/facebookresearch/atlas-lean/blob/538731db6bf8b2036d7a0d04495bd46a65577e66/graph/roadmap/RingTheory/factorization-domains/factorization-in-polynomial-rings/rational-root-theorem.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Proposition 1.11, p. 11, proves the numerator and denominator tests for rational roots of integer polynomials. The arbitrary unique factorization domain is the scope of the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [num_dvd_of_is_root](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/RationalRoot.lean#L68 "num_dvd_of_is_root").
