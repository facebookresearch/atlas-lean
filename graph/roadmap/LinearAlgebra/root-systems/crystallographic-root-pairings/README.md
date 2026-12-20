# Crystallographic root pairings

A root pairing over a commutative ring is crystallographic if, for every root and every coroot, their pairing lies in the image of the canonical map from the integers to that ring.

## Idea

It is the pairings that must come from integers; the ambient modules need not themselves be modules over the integers alone.

## Statements

- [Integral root and coroot pairings](integral-root-and-coroot-pairings.md) (`RootPairing.IsCrystallographic`)

## In Mathlib

- [`RootPairing.coxeterWeightIn_mem_set_of_isCrystallographic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/RootSystem/Finite/Lemmas.lean#L74 "RootPairing.coxeterWeightIn_mem_set_of_isCrystallographic"): for a crystallographic pairing with finite index set over a commutative ring of characteristic zero, the integral Coxeter weight of two indexed roots belongs to $\{0,1,2,3,4\}$.
