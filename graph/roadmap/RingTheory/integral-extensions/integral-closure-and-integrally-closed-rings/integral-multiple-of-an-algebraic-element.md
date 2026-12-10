# Multiplication by a nonzero scalar makes an algebraic element integral

Let $A$ be a commutative ring with identity, let $B$ be a unital $A$-algebra whose multiplication need not commute, and write $\iota:A\to B$ for its structure map. Suppose $x\in B$ is algebraic over $A$: some nonzero polynomial in $A[T]$ vanishes at $x$. There is a scalar $d\in A$, $d\ne0$, such that $\iota(d)x$ satisfies a monic polynomial over $A$.

## Remarks

No injectivity of the structure map is required. When $A$ is a domain with fraction field $K$ and $B$ is a field extension of $K$, [IsFractionRing.isAlgebraic_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integral.lean#L146 "IsFractionRing.isAlgebraic_iff") identifies that hypothesis with algebraicity over the fraction field.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (March 23, 2020), §6, Proposition 6.7, p. 27, for an element of a field extension algebraic over the fraction field; the arbitrary-algebra statement is not asserted there.
- Mathlib: [IsAlgebraic.exists_integral_multiple](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/Integral.lean#L162 "IsAlgebraic.exists_integral_multiple").
