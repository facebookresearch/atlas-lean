# Outer measures from covering costs

Suppose $m$ assigns a value in $[0,∞]$ to every subset of $X$, with $m(∅)=0$. Its induced outer measure assigns to $S$ the infimum of $∑_n m(E_n)$ over all sequences of subsets whose union contains $S$.

## Idea

A cover can replace an expensive set by many cheaper pieces. The infimum allows the costs of successive covers to approach the assigned value even if no single cover attains it.

## Statements

- [A set function induces an outer measure by covers](a-set-function-induces-an-outer-measure-by-cover.md) — `MeasureTheory.OuterMeasure.ofFunction`.

## In Mathlib

- [`Mathlib/MeasureTheory/OuterMeasure/Induced`: starting with costs given only on an admissible family](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/OuterMeasure/Induced.lean#L160 "MeasureTheory.inducedOuterMeasure")
