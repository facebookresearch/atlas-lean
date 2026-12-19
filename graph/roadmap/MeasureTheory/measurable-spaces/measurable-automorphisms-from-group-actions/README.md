# Measurable automorphisms from group actions

Suppose a group $G$ acts on a measurable space $X$ and each fixed group element acts by a measurable map. For every $g∈G$, the map $x↦g⋅x$ is a measurable equivalence of $X$ with itself, with inverse $x↦g^{-1}⋅x$.

## Idea

The action by the inverse element provides both the inverse function and its measurability; a measurable structure on the group is not needed.

## Statements

- [Action by a fixed group element](action-by-a-fixed-group-element.md) — `MeasurableEquiv.smul`.

## In Mathlib

- [`Mathlib/MeasureTheory/Group/Pointwise`: images of measurable sets under a group element](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/Pointwise.lean#L29 "MeasurableSet.const_smul")
