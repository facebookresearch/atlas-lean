# Reduction maps modulo powers of an ideal

For a two-sided ideal $I$ of a unital associative ring $R$ and integers $m\geq n\geq0$, reduction sends the class of $x$ modulo $I^m$ to its class modulo $I^n$. The map is a unital ring homomorphism because $I^m\subseteq I^n$. Level zero is the zero ring since $I^0=R$.

## Idea

Changing precision leaves the representative alone and identifies more representatives. The kernel measures this loss. For a commutative ring and positive lower level, the map between successive levels reflects units, but it need not produce a unit representative in the original ring. For the transition map on residue classes, see [The transition map preserves representatives](../../../congruences-and-the-chinese-remainder-theorem/reduction-between-quotients-by-ideal-powers/the-transition-map-preserves-representatives.md).

## Statements

- [Reduction from a higher ideal power to a lower one](reduce-to-a-lower-power.md)
- [The kernel of reduction between nested quotient rings](kernel-of-further-reduction.md) — describes the loss of information for any nested pair of two-sided ideals.
- [A unit at positive precision is already a unit one level higher](units-at-positive-levels.md) — gives the unit-reflection property at consecutive positive levels under commutativity.

## Background

- [The completed inclusion of a filtration step has image the reduction kernel](../../../../local-rings/adic-and-derived-completion/adic-completion/functoriality-of-adic-completions/image-of-a-completed-filtration-step.md)

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), §24, p. 108, for the quotient tower over a commutative ring.
