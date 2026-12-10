# Fraction field of the integral closure in an algebraic extension

Let $A$ be an integral domain with fraction field $K$, and let $L/K$ be algebraic. If $C$ is the integral closure of $A$ in $L$, then its fraction field, viewed inside $L$, is all of $L$. In particular, every element of $L$ can be written as $b/c$ with $b,c\in C$ and $c\ne0$.

## Remarks

Mathlib asks for an injective coefficient map and algebraicity of $L$ over $A$. The latter condition is expressed over the fraction field by [IsFractionRing.comap_isAlgebraic_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integral.lean#L163 "IsFractionRing.comap_isAlgebraic_iff"). No finite degree is required.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (March 23, 2020), §6, Corollary 6.8 and proof, p. 27.
- Mathlib: [integralClosure.isFractionRing_of_algebraic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integral.lean#L431 "integralClosure.isFractionRing_of_algebraic").
