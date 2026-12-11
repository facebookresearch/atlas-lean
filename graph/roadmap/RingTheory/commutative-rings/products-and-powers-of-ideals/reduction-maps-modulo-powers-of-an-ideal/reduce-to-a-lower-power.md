# Reduction from a higher ideal power to a lower one

Let $I$ be a two-sided ideal of an associative ring $R$ with identity. For natural numbers $n\le m$, the containment $I^m\subseteq I^n$ defines a unital ring homomorphism

$$\rho_{m,n}:R/I^m\longrightarrow R/I^n,\qquad x+I^m\longmapsto x+I^n.$$

The representative stays fixed as the modulus changes. Here $I^0=R$, so the target at level zero is the zero ring. The ring need not be commutative.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), §24, p. 108, opening quotient system in the commutative-ring setting. The pinned map allows two-sided ideals in an associative ring.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Ideal.Quotient.factorPow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/PowTransition.lean#L144 "Ideal.Quotient.factorPow").
