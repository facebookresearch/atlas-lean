# Prepending a finite-support coordinate

For a type with zero, a value $y$ and a finitely supported function $s$ on the first $n$ natural indices, prepending gives a finitely supported function on $n+1$ indices with value $y$ at zero and value $s(i)$ at $i+1$.

## Idea

Prepending zero to the vector $(2,0)$ gives $(0,2,0)$. No new nonzero value was added, but its old index zero has become index one.

## Statements

- [Prepending a finite-support coordinate (`Finsupp.cons`)](the-construction-in-detail.md).

## In Mathlib

- [Restricting a function on optional indices to its present coordinates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/Option.lean#L53 "Finsupp.some").
