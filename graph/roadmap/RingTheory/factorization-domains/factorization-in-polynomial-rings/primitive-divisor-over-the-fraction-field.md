# A primitive polynomial that divides over the field of fractions divides over the ring

Let $R$ be a GCD domain: an integral domain in which every pair of elements has a greatest common divisor. Let $K$ be a field of fractions of $R$. Take $f,g\in R[T]$ and suppose $f$ is primitive, so every constant dividing $f$ in $R[T]$ is a unit of $R$. If the image of $f$ divides the image of $g$ in $K[T]$, then there is a polynomial $q\in R[T]$ with $g=fq$. No primitivity or nonzero hypothesis is imposed on $g$.

## Remarks

- See also the [equivalence for divisibility](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussLemma.lean#L306 "Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map").

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 9, item 9.23, p. 118: divisibility descent over a unique factorization domain. The source does not treat arbitrary GCD domains here.
- Pinned formal statement: [Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussLemma.lean#L296 "Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map").
