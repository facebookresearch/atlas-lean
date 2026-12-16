# When positive powers detect divisibility

Let $R$ be an integral domain that is integrally closed in its fraction field. For $a,b\in R$ and an integer $n>0$, one has $a^n\mid b^n$ in $R$ if and only if $a\mid b$ in $R$, including when one of the elements is zero.

## Idea

For $a\ne0$, divisibility of the powers says that $(b/a)^n$ belongs to $R$. The fraction $b/a$ then satisfies a monic equation over $R$, and integral closedness puts $b/a$ back in $R$. Divisibility in both directions yields the corresponding statement about associates; the relative version instead tests membership in the image of the base ring.

Related reading: [Transitivity of integrality](../../integrality-transitive.md), [The square-and-cube test for a seminormal extension](../seminormal-rings-and-subintegral-extensions/square-and-cube.md).

## Statements

- [Divisibility is reflected by equal positive exponents in an integrally closed domain](divisibility.md)
- [An integral positive power detects membership in a relatively integrally closed base](integral-power.md) — gives the relative membership test that detects a fraction from one integral positive power.
- [Association is reflected by equal positive exponents in an integrally closed domain](association.md) — applies divisibility in both directions to test association.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean`, lines 181, 323 and 343: the relative power criterion, divisibility and association, respectively.
