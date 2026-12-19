# Countably generated σ-algebras

A σ-algebra on $X$ is countably generated if some countable family of subsets of $X$ generates it: it is the smallest σ-algebra containing that family.

## Idea

On the natural numbers the singleton sets form a countable generating family. Taking their countable unions recovers every subset, far more sets than there were generators.

## Statements

- [A countable generating family](a-countable-generating-family.md) — `MeasurableSpace.CountablyGenerated`.

## In Mathlib

- [`Mathlib/MeasureTheory/MeasurableSpace/Card`: bounding the number of sets that a family generates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/Card.lean#L206 "MeasurableSpace.cardinal_measurableSet_le")
