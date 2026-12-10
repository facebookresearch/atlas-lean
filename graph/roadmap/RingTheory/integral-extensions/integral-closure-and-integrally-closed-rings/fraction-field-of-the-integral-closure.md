# Fraction field of the integral closure in an algebraic extension

Let $A$ be a commutative ring with identity, $L$ a field, and $\iota:A\to L$ an injective unital ring homomorphism. Suppose every element of $L$ is algebraic over $A$ via $\iota$. If $C$ is the subring of elements of $L$ integral over $A$, then $L$ is the field of fractions of $C$: each element of $L$ is $b/c$ for some $b,c\in C$ with $c\ne0$.

## Remarks

When $K$ is the fraction field of $A$ and $L$ is a field extension of $K$, [IsFractionRing.comap_isAlgebraic_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integral.lean#L163 "IsFractionRing.comap_isAlgebraic_iff") compares algebraicity of $L$ over $A$ and over $K$.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (March 23, 2020), §6, Corollary 6.8 and proof, p. 27, in the formulation using an algebraic extension of the fraction field of an integral domain.
- Mathlib: [integralClosure.isFractionRing_of_algebraic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integral.lean#L431 "integralClosure.isFractionRing_of_algebraic").
