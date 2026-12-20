# Locally constant functions

A function $f$ from a topological space $X$ to a type $Y$ is locally constant when the preimage under $f$ of every subset of $Y$ is open in $X$.

## Idea

Equivalently every point has a neighbourhood on which $f$ is constant. Locally constant functions are continuous for any topology on $Y$, and on a connected space they are constant.

## Statements

- [Locally constant functions (`IsLocallyConstant`)](locally-constant-functions.md)

## In Mathlib

- [Locally constant functions into a topological algebra form a subalgebra of the continuous functions, via an algebra map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/LocallyConstant.lean#L52 "LocallyConstant.toContinuousMapAlgHom")
