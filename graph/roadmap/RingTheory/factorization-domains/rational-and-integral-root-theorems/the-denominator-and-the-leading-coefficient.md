# The denominator of a root divides the leading coefficient

Let $A$ be a unique factorization domain and $K$ its fraction field. Suppose $p\in A[X]$ vanishes at $x\in K$, and write $x=a/b$ using the chosen reduced numerator and denominator in $A$, so $b\ne0$ and no nonunit divides both $a$ and $b$. Then $b$ divides the leading coefficient of $p$ in $A$. There is no positive-degree or nonzero-constant-term hypothesis. For $p=0$, the leading coefficient is defined to be zero.

## Related results

- [Rational root theorem](https://github.com/facebookresearch/atlas-lean/blob/538731db6bf8b2036d7a0d04495bd46a65577e66/graph/roadmap/RingTheory/factorization-domains/factorization-in-polynomial-rings/rational-root-theorem.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Proposition 1.11, p. 11, proves the numerator and denominator tests for rational roots of integer polynomials. The arbitrary unique factorization domain is the scope of the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [den_dvd_of_is_root](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/RationalRoot.lean#L88 "den_dvd_of_is_root").
