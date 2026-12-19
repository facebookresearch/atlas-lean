# Product measures from parallel kernels

For s-finite kernels $P:X\to Y$ and $Q:U\to V$, their parallel composition at $(x,u)$ is the product measure $P(x)\times Q(u)$ on $Y\times V$. Here an s-finite kernel is a countable sum of finite kernels.

## Idea

The two inputs may vary separately. Taking them to be the same input recovers the common-input product construction, unlike a sequential transition that uses the first output as information.

## Statements

- [Parallel composition at a pair of inputs](parallel-composition-at-a-pair-of-inputs.md) (`ProbabilityTheory.Kernel.parallelComp_apply`)

## In Mathlib

- [`ProbabilityTheory.Kernel.prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/Prod.lean#L49 "ProbabilityTheory.Kernel.prod"): product of two transitions starting at the same input.
