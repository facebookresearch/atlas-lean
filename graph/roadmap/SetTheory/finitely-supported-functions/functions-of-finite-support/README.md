# Functions of finite support

For a domain $I$ and value type $M$ with zero, a finitely supported function consists of a function from $I$ to $M$, a finite set of indices, and the assertion that an index belongs to this set exactly when its value is nonzero.

## Idea

A table of nonzero coefficients needs no row for a missing index: reading that index returns zero. The exact support tells a sum which rows it needs to visit.

## Statements

- [Functions of finite support (`Finsupp`)](the-construction-in-detail.md).

## In Mathlib

- [The finite graph records each support index together with its value](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/Basic.lean#L56 "Finsupp.graph").
