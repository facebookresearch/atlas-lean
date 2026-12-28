# Random variables with Gaussian law

A function from a measured space into a measurable topological real module has Gaussian law if it is almost everywhere measurable and its pushforward measure is Gaussian.

## Idea

The law forgets the particular outcome space. Changing a random variable on a null set does not change its law.

## Statements

- [Almost-everywhere measurability and a Gaussian pushforward](almost-everywhere-measurability-and-a-gaussian-p.md) (`ProbabilityTheory.HasGaussianLaw`)

## In Mathlib

- [`ProbabilityTheory.HasGaussianLaw.congr`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gaussian/HasGaussianLaw/Basic.lean#L43 "ProbabilityTheory.HasGaussianLaw.congr"): Transport of Gaussian law across almost-everywhere equality.
