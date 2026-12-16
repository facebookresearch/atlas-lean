# Rank after localization

Let $R$ be a commutative ring, $S$ a multiplicative submonoid of its non-zero-divisors, and $M,N$ two $R$-modules whose underlying types lie in the same Lean universe. If an $R$-linear map $M\to N$ exhibits $N$ as the localization of $M$ at $S$, their cardinal ranks over $R$ are equal without a universe lift.

## Idea

The rank on the target is still measured over the original ring. Inverting denominators changes which scalar equations one can solve without changing this rank.

## Statements

- [Localizing at non-zero-divisors preserves rank](localizing-at-non-zero-divisors-preserves-rank.md)

## In Mathlib

- [`IsLocalizedModule.lift_rank_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Localization.lean#L45 "IsLocalizedModule.lift_rank_eq"): if the module types have different universe levels, the equality compares the ranks after lifting them to a common universe.
