# Units and cancellation over Artinian rings

In a left Artinian semiring, cancelling an element on the right already tests whether it is invertible. Reversing the multiplication reverses the relevant chain condition. In rings the test can be expressed using annihilators. A related result applies to integral elements of algebras even when only the base ring is known to be Artinian.

## One-sided inverses and cancellation

- [One-sided inverses are two-sided in a left Artinian semiring](one-sided-inverses.md)
- [Right cancellation detects units in a left Artinian semiring](right-multiplication.md)
- [Left cancellation detects units in a right Artinian semiring](left-multiplication.md)

## Annihilator tests

- [Units and non-zero-divisors in a left Artinian ring](non-zero-divisors.md)
- [An integral element over an Artinian base is a unit exactly when it is a non-zero-divisor](integral-element.md)

## Related results

- [Artinian ring](../artinian-ring.md)
- [An Artinian integral domain is a field](../artinian-domain-field.md)
- [A finite-dimensional algebra over a field is Artinian](../finite-dimensional-algebra-artinian.md)
- [An injective endomorphism of an Artinian semimodule is surjective](https://github.com/facebookresearch/atlas-lean/blob/66137336cc93737c816dab6ec058bc136e4eaca3/graph/roadmap/RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/stable-images-of-artinian-endomorphisms/injective-implies-surjective.md)

## Sources

- Josh Carr, [*Classical Rings*](https://billcookmath.com/theses/2016-05-Josh_Carr-Classical_Rings_%28double_spaced%29.pdf), honors thesis, Appalachian State University, May 2016, Theorem 6.2, pp. 37–38, for the commutative Artinian ring case.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [one-sided inverses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L375-L379), [cancellation and non-zero-divisors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L437-L478), and [the test for an integral element](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Algebra.lean#L26-L46).
