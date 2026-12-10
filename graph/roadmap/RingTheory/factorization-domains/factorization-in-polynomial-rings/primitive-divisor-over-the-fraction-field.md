# A primitive polynomial that divides over the field of fractions divides over the ring

Let $R$ be a unique factorization domain with field of fractions $Q$, and let $f, g \in R[T]$ with $f$ [primitive](primitive-polynomial.md). If $f$ divides $g$ in $Q[T]$, then $f$ divides $g$ in $R[T]$: there is $q \in R[T]$ with $fq = g$.

## Depends on

- [Primitive polynomial over a unique factorization domain](primitive-polynomial.md)
- [Field](../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [The content of a product is the product of the contents](content-is-multiplicative.md)
- [Every polynomial over the field of fractions is a constant times a primitive polynomial](content-decomposition.md)

## Remarks

- Mathlib proves this over an integral domain $R$ with a gcd structure and its field of fractions $K$: a primitive $p \in R[X]$ divides $q \in R[X]$ if and only if the image of $p$ divides the image of $q$ in $K[X]$ ([Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussLemma.lean#L306 "Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map")).

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10, September 2022, https://www.jmilne.org/math/CourseNotes/FT.pdf, Chapter 9, subsection "Gauss's lemma", item 9.23, p. 118.
