# Integral closure inside a polynomial algebra is coefficientwise

Let $B$ be a commutative algebra over a commutative ring $A$ with identity, and let $C$ be the integral closure of $A$ in $B$. For $p\in B[T]$, integrality over $A[T]$ is equivalent to integrality over $A$ of every coefficient of $p$. Equivalently, inside $B[T]$ the integral closure of $A[T]$ is the polynomial subring $C[T]$.

## Remarks

The ambient algebra is $B[T]$, not a field of rational functions. The map $A[T]\to B[T]$ sends each coefficient through the given homomorphism $A\to B$ and fixes $T$.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (March 23, 2020), §6, Proposition 6.18 and its proof, pp. 29–30; Exercise 6.20, p. 30, for the reverse implication.
- Mathlib: [Polynomial.isIntegral_iff_isIntegral_coeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/IsIntegral.lean#L158 "Polynomial.isIntegral_iff_isIntegral_coeff").
