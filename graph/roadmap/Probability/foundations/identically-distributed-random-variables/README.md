# Identically distributed random variables

Let $f$ and $g$ take values in the same measurable space, with source measures $μ$ and $ν$ respectively. They are identically distributed when each is almost everywhere measurable for its own source measure and the pushforwards of $μ$ by $f$ and $ν$ by $g$ are equal. Neither source measure is required to be a probability measure.

## Idea

The samples need not be defined on the same outcome space. A measurable event in the common target provides a comparison both source spaces can make.

## Statements

- [Equality in distribution on possibly different measure spaces](equality-in-distribution-on-possibly-different-m.md) (`ProbabilityTheory.IdentDistrib`)

## In Mathlib

- [`ProbabilityTheory.IdentDistrib.prodMk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/IdentDistribIndep.lean#L39 "ProbabilityTheory.IdentDistrib.prodMk"): independent pairs have equal joint laws if their respective coordinates have equal laws and the first source measure is finite.
