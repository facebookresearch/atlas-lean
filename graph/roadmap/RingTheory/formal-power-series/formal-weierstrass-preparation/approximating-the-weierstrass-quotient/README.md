# Approximating the Weierstrass quotient

Let $A$ be a commutative ring with identity, complete and separated for the powers of an ideal $I$. Let $g\in A[[X]]$, let $d$ be the first index of a coefficient of $g$ that is nonzero modulo $I$ ($d=0$ if there is none), and assume $g_d$ is a unit of $A$. Then for every $f\in A[[X]]$, the coefficientwise limit $q$ of the quotient approximants and the polynomial $r$ formed by the coefficients of $f-gq$ in degrees below $d$ satisfy $f=gq+r$ with $\deg r<d$.

## Idea

To divide a series $f$ by $g$, the quotient need only cancel the residual coefficients that are too high to fit in the polynomial remainder. Each correction improves these coefficients by a power of the ideal. For each fixed power of the ideal, every coefficient of the quotient approximants eventually stays the same modulo that power, including the coefficients below the remainder cutoff. Precompleteness gives a limit; separation lets the congruences give an exact identity. This constructs the [quotient and remainder of formal Weierstrass division](../division-pair.md); see also [division over a complete local ring](../division-existence.md) and its [uniqueness over a separated local ring](../division-uniqueness.md).

## Statements

- [The limit quotient and the polynomial remainder give exact division](division-by-the-quotient-limit.md)
- [The unit coefficient that permits Weierstrass division](divisor-test.md): the hypothesis on the divisor.
- [Correcting an approximate quotient with the shifted divisor](quotient-iteration.md): the quotient approximants.
- [Precision of the residual above the remainder cutoff](residual-above-the-cutoff.md): what one iteration controls.
- [Precision of successive quotient corrections](successive-quotient-differences.md): what one iteration controls.
- [The coefficientwise limit agrees with each quotient approximant](coefficientwise-quotient-limit.md): passing to the limit.

## Sources

- Marcel Mohyla, [*The Iwasawa Algebra*](https://math.uni.lu/~wiese/teaching/Iwasawa-files/IwasawaAlgebra.pdf), 14 May 2008, proof of Theorem 4.2, p. 2, for lifting a division through successive powers of $(p)$ in $\mathbb Z_p[[X]]$; it is not the source of the general recurrence.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [divisor and iteration](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L161-L220), [coefficient estimates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L224-L258), and [the limit and division identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L267-L312).
