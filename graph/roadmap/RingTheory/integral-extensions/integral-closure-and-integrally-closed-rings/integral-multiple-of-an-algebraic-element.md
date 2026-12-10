# An algebraic element has a nonzero integral multiple

Let $A$ be an integral domain, $K$ its fraction field, and $L$ a field containing $K$. Given $x\in L$ algebraic over $K$, there is a nonzero $d\in A$ for which $dx$ is integral over $A$.

## Remarks

The formal multiplier theorem uses algebraicity over the coefficient ring. For $A$ and $K$ here, [IsFractionRing.isAlgebraic_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integral.lean#L146 "IsFractionRing.isAlgebraic_iff") identifies that hypothesis with algebraicity over the fraction field.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (March 23, 2020), §6, Proposition 6.7, p. 27.
- Mathlib: [IsAlgebraic.exists_integral_multiple](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/Integral.lean#L162 "IsAlgebraic.exists_integral_multiple").
