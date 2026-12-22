# Bases and simple roots

A base of a root pairing over a commutative ring selects finitely many indices. Both the selected roots and the selected coroots are linearly independent over the ring. Every root, up to an overall sign, is a sum of selected roots with nonnegative integer coefficients; the same condition holds for every coroot using the selected coroots.

## Idea

In type $A_2$, the positives relative to a base $a,b$ are $a,b,a+b$. Their negatives need no new generators: the choice of the two simple roots separates the six roots into two halves.

## Statements

- [Simple roots and coroots](simple-roots-and-coroots.md) (`RootPairing.Base`)

## In Mathlib

- [`RootPairing.nonempty_base`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/RootSystem/BaseExists.lean#L321 "RootPairing.nonempty_base"): a finite reduced crystallographic root system over a field of characteristic zero has a base.
