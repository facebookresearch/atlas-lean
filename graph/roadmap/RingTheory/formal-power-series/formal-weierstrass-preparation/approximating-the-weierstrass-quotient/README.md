# Approximating the Weierstrass quotient

To divide a series $f$ by $g$, the quotient need only cancel the residual coefficients that are too high to fit in the polynomial remainder. Each correction improves these coefficients by a power of the ideal. For each fixed power of the ideal, every coefficient of the quotient approximants eventually stays the same modulo that power, including the coefficients below the remainder cutoff. Precompleteness gives a limit; separation lets the congruences give an exact identity.

## Choosing the divisor and the correction

- [The unit coefficient that permits Weierstrass division](divisor-test.md)
- [Correcting an approximate quotient with the shifted divisor](quotient-iteration.md)

## What one iteration controls

- [Precision of the residual above the remainder cutoff](residual-above-the-cutoff.md)
- [Precision of successive quotient corrections](successive-quotient-differences.md)

## Passing to the quotient

- [The coefficientwise limit agrees with each quotient approximant](coefficientwise-quotient-limit.md)
- [The limit quotient and the polynomial remainder give exact division](division-by-the-quotient-limit.md)

## Related results

- [Quotient and remainder in formal Weierstrass division](../division-pair.md)
- [Formal Weierstrass division over a complete local ring](../division-existence.md)
- [Uniqueness of formal division over a separated local ring](../division-uniqueness.md)

## Sources

- Marcel Mohyla, [*The Iwasawa Algebra*](https://math.uni.lu/~wiese/teaching/Iwasawa-files/IwasawaAlgebra.pdf), 14 May 2008, proof of Theorem 4.2, p. 2, for lifting a division through successive powers of $(p)$ in $\mathbb Z_p[[X]]$; it is not the source of the general recurrence.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [divisor and iteration](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L161-L220), [coefficient estimates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L224-L258), and [the limit and division identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L267-L312).
