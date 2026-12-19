# Coordinate intervals of finite-support functions

Let the indices have decidable equality and let the value type have a zero and a locally finite partial order. For finitely supported $f,g$, their coordinate-interval function at $i$ is the finite inclusive interval from $f(i)$ to $g(i)$. It has support the union of the two input supports, taking the singleton containing zero as the default finite set.

## Idea

Away from both input supports the interval is from zero to zero, so it is exactly the default singleton.

## Statements

- [Coordinate intervals of finite-support functions (`Finsupp.rangeIcc`)](the-construction-in-detail.md).

## In Mathlib

- [Coordinate intervals when the ordered value type can depend on the index](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/DFinsupp/Interval.lean#L115 "DFinsupp.rangeIcc_apply").
