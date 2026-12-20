# Ideal powers as a neighbourhood basis at zero

Let $I$ be an ideal of a commutative ring $R$. In the $I$-adic topology on $R$, a set is a neighbourhood of zero exactly when it contains $I^n$ for some natural number $n$, including $n=0$ with $I^0=R$.

## Idea

Two elements are close when their difference is invisible modulo a high power of the ideal. Increasing the power makes the congruence test finer, without requiring a choice of generators for the ideal.

## Statements

- [Powers of an ideal as a neighbourhood basis (`Ideal.hasBasis_nhds_zero_adic`)](powers-of-an-ideal-as-a-neighbourhood-basis.md)

## In Mathlib

- [Algebraic adic completeness versus completeness and Hausdorff separation for a compatible adic uniformity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/Topology.lean#L74 "IsAdic.isAdicComplete_iff")
