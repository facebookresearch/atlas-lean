# A primitive polynomial that divides over the field of fractions divides over the ring

Let $R$ be a unique factorization domain with field of fractions $Q$, and let $f, g \in R[T]$ with $f$ primitive. If $f$ divides $g$ in $Q[T]$, then $f$ divides $g$ in $R[T]$: there is $q \in R[T]$ with $fq = g$.

## Remarks

- The credited [descent of divisibility](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussLemma.lean#L296 "Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map") holds over any GCD domain and requires only the divisor to be primitive. See also the [equivalence for divisibility](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussLemma.lean#L306 "Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map").

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10, September 2022, https://www.jmilne.org/math/CourseNotes/FT.pdf, Chapter 9, subsection "Gauss's lemma", item 9.23, p. 118.
