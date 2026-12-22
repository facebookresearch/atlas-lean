# Reduction between quotients by ideal powers

Let $I$ be a two-sided ideal of a ring $R$ and let $n\le m$ be natural numbers. The transition homomorphism $R/I^m\to R/I^n$ sends the class of $x\in R$ modulo $I^m$ to its class modulo $I^n$; it is well defined because $I^m\subseteq I^n$.

## Idea

Reducing an integer modulo one hundred and then modulo ten forgets the tens digit. The transition map is well defined because a change of representative by a multiple of one hundred cannot affect the units digit. The kernel describes exactly which classes become indistinguishable at lower precision. In a commutative ring, an element that reduces to a unit at positive precision is already a unit one level higher; it need not lift to a unit of the original ring.

## Statements

- [The transition map preserves representatives (`Ideal.Quotient.factorPow`)](the-transition-map-preserves-representatives.md)
- [The kernel of reduction between nested quotient rings](kernel-of-further-reduction.md) — describes the loss of information for any nested pair of two-sided ideals.
- [A unit at positive precision is already a unit one level higher](units-at-positive-levels.md) — gives the unit-reflection property at consecutive positive levels under commutativity.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), §24, p. 108, for the quotient tower over a commutative ring.
