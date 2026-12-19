# A monic generator for a nonzero polynomial ideal over a field

Let $k$ be a field and let $I$ be a nonzero ideal of the polynomial ring $k[X]$ in one indeterminate. There is a polynomial $f\in k[X]$ with leading coefficient $1$ such that

$$I=(f).$$

Thus every member of $I$ is a multiple of $f$ in $k[X]$. Only the zero ideal is excluded; the hypothesis does not require $I$ to be proper or prime.

## Related results

- [Euclidean division makes all ideals principal](../euclidean-implies-principal.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), item 1.9, p. 11, for the monic choice of a generator when the coefficients form a field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.exists_monic_span](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/MonicSpan.lean#L26 "Polynomial.exists_monic_span").
