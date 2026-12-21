# Triviality of a valuation on the base scalars

Let $A$ be a commutative semiring, $B$ a unital ring with an $A$-algebra structure, and $\iota:A\to B$ its structure map. Suppose $v$ is a multiplicative nonarchimedean valuation on $B$ with values in a linearly ordered commutative monoid with zero. The valuation is **trivial on $A$** if

$$v(\iota(a))=1\qquad\text{for every }a\in A\text{ with }a\ne0.$$

The test is on elements nonzero in the base. It does not require $v$ to take value one on every nonzero element of $B$, or require the target to be a group.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08 (19 July 2020), Example 7.1(c), p. 106, for the trivial absolute value on a field, and the function-field example on p. 113 for triviality on constants. The definition here applies to a semiring acting on a ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Valuation.IsTrivialOn](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Basic.lean#L691 "Valuation.IsTrivialOn").
