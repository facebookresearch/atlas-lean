# Pointwise comparison of finite-support functions

For finitely supported functions $f,g$ with values in a type with zero and a comparison relation, $f\le g$ if and only if $f(i)\le g(i)$ at every index $i$.

## Idea

Unlike a lexicographic comparison, this tests all coordinates.

## Statements

- [Pointwise comparison of finite-support functions (`Finsupp.le_def`)](the-statement-in-detail.md).

## In Mathlib

- [Pointwise comparison with a comparison relation in each fibre](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/DFinsupp/Order.lean#L45 "DFinsupp.le_def").
- [Comparing sums using inequalities at each support coordinate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/Order.lean#L53 "Finsupp.sum_le_sum").
