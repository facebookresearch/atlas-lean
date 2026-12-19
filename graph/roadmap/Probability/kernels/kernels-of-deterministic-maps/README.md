# Kernels of deterministic maps

For a measurable map $f:X\to Y$, the deterministic kernel sends each input $x$ to the Dirac measure at $f(x)$.

## Idea

For a measurable output event the resulting mass is either zero or one: all that matters is whether the prescribed output lies in that event.

## Statements

- [Point masses along a measurable map](point-masses-along-a-measurable-map.md) (`ProbabilityTheory.Kernel.deterministic`)

## In Mathlib

- [Representing a deterministic kernel by a measurable map (`ProbabilityTheory.Kernel.IsDeterministic.exists_eq_deterministic`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Deterministic.lean#L109 "ProbabilityTheory.Kernel.IsDeterministic.exists_eq_deterministic").
