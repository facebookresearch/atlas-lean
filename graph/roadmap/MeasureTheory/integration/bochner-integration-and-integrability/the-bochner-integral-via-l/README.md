# The Bochner integral via L¹

Let $μ$ be a measure and $f$ an integrable function into a real Banach space. Its Bochner integral equals the value of the integration operator on $L¹(μ)$, the space of integrable functions modulo almost-everywhere equality, at the class represented by $f$.

## Idea

Two integrable representatives equal almost everywhere determine the same input to the operator. This separates the choice of pointwise representative from the integration operation.

## Statements

- [Integration factors through the L¹ class](integration-factors-through-the-l-class.md) — `MeasureTheory.integral_eq`.

## In Mathlib

- [`MeasureTheory.L1.integral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/L1.lean#L534 "MeasureTheory.L1.integral") — integration on L¹ classes.
