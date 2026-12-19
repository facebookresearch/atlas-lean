# Invariant basis number and rank conditions

A semiring $R$ has invariant basis number if, for all natural numbers $n,m$, the existence of an $R$-linear equivalence from $R^n$ to $R^m$ implies $n=m$.

## Idea

It is the number of coordinates, not the coordinates themselves, that must be preserved. Rank conditions test this using injections or surjections instead of equivalences.

## Statements

- [Invariant basis number for finite free modules](invariant-basis-number-for-finite-free-modules.md) (`InvariantBasisNumber`)

## In Mathlib

- [The strong rank condition for a nontrivial commutative ring (`commRing_strongRankCondition`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FreeModule/StrongRankCondition.lean#L39 "commRing_strongRankCondition").
- [Testing invariant basis number with rectangular matrices (`invariantBasisNumber_iff_matrix`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/InvariantBasisNumber.lean#L49 "invariantBasisNumber_iff_matrix").
