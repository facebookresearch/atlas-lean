# Pushforward of a kernel

Given a kernel $P:X\to Y$ and a function $f:Y\to Z$ between measurable spaces, Mathlib's mapped kernel sends $x$ to the pushforward of $P(x)$ along $f$ when $f$ is measurable. For a nonmeasurable $f$ the construction returns the zero kernel.

## Idea

A measurable observation of a random output can merge several possible outcomes into one. Their masses accumulate on the same observed event.

## Statements

- [Transporting the output measure](transporting-the-output-measure.md) (`ProbabilityTheory.Kernel.map`)
