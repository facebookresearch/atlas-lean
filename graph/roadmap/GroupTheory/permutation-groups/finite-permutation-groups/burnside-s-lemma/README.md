# Burnside's lemma

Let a group $G$ act on a set $X$, and let $X/G$ denote its set of orbits. There is a bijection from the pairs $(g,x)\in G\times X$ satisfying $g\cdot x=x$ to $(X/G)\times G$. Neither $G$ nor $X$ is required to be finite.

## Idea

A fixed point here carries a label: the group element that fixes it. The bijection organises these labelled points by orbit.

Source: Mathlib, [`MulAction.sigmaFixedByEquivOrbitsProdGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Quotient.lean#L241 "MulAction.sigmaFixedByEquivOrbitsProdGroup").

## Statements

- [The fixed-point incidence bijection](fixed-point-incidence-bijection.md)

## Background

- [The finite counting formula](../../group-actions/burnside-lemma.md)
