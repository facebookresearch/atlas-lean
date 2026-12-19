# Countably generated σ-algebras

A σ-algebra on $X$ is countably generated if some countable family of subsets of $X$ generates it: it is the smallest σ-algebra containing that family.

## Idea

The singletons generate the σ-algebra of all subsets of $\mathbb N$: each subset is a countable union of its singletons. The family of generators is countable even though the σ-algebra is not.

## Statements

- [A countable generating family](a-countable-generating-family.md) — `MeasurableSpace.CountablyGenerated`.

## In Mathlib

- [`Mathlib/MeasureTheory/MeasurableSpace/Card`: bounding the number of sets that a family generates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/Card.lean#L206 "MeasurableSpace.cardinal_measurableSet_le")
