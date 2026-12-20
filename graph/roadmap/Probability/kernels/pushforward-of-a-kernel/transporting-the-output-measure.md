# Transporting the output measure

Given a kernel $P:X\to Y$ and a function $f:Y\to Z$ between measurable spaces, Mathlib's mapped kernel sends $x$ to the pushforward of $P(x)$ along $f$ when $f$ is measurable. For a nonmeasurable $f$ the construction returns the zero kernel.

Source: Mathlib, [`ProbabilityTheory.Kernel.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/MapComap.lean#L62 "ProbabilityTheory.Kernel.map").
