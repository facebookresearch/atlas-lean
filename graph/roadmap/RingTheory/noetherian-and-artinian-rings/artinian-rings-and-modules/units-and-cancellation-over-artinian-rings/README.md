# Units and cancellation over Artinian rings

Let $R$ be an associative unital ring satisfying the descending chain condition on left ideals. An element $a\in R$ has a two-sided inverse if and only if it is a non-zero-divisor on both sides: for every $x\in R$, $ax=0$ implies $x=0$, and $xa=0$ implies $x=0$.

## Idea

In an arbitrary ring, an element that cancels on both sides need not be invertible: the polynomial variable over a field is a non-zero-divisor with no polynomial inverse. A chain condition rules this out. In a left Artinian semiring a one-sided inverse is already two-sided, and cancelling an element on the right already tests whether it is invertible; reversing the multiplication reverses the relevant chain condition. In rings the test can be expressed using annihilators. A related result applies to integral elements of algebras even when only the base ring is known to be Artinian.

## Statements

- [Units and non-zero-divisors in a left Artinian ring](non-zero-divisors.md): the main statement.
- [One-sided inverses are two-sided in a left Artinian semiring](one-sided-inverses.md)
- [Right cancellation detects units in a left Artinian semiring](right-multiplication.md) Right cancellation alone detects units here, even without additive inverses.
- [Left cancellation detects units in a right Artinian semiring](left-multiplication.md)
- [An integral element over an Artinian base is a unit exactly when it is a non-zero-divisor](integral-element.md)

## Related results

- [Artinian ring](../artinian-ring.md)
- [An Artinian integral domain is a field](../artinian-domain-field.md)
- [A finite-dimensional algebra over a field is Artinian](../finite-dimensional-algebra-artinian.md)

## Sources

- Josh Carr, [*Classical Rings*](https://billcookmath.com/theses/2016-05-Josh_Carr-Classical_Rings_%28double_spaced%29.pdf), honors thesis, Appalachian State University, May 2016, Theorem 6.2, pp. 37–38, for the commutative Artinian ring case.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [one-sided inverses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L375-L379), [cancellation and non-zero-divisors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L437-L478), and [the test for an integral element](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Algebra.lean#L26-L46).
