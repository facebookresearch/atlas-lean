# Two-pointed types

A two-pointing of a type $A$ consists of an ordered pair $(a,b)$ of elements of $A$ together with a proof that $a$ and $b$ are different.

## Idea

The order remembers which point is first. Merely knowing that two distinct elements exist does not specify either one.

## Statements

- [Choosing two distinct points](choosing-two-distinct-points.md) (`TwoPointing`).

## In Mathlib

- [Nontriviality asserts the existence of distinct points without choosing a pair](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Nontrivial/Defs.lean#L28 "Nontrivial").
