# Gaussian processes

Let $X$ be a process with values in a real module equipped with a topology and a measurable structure, and let $P$ be a measure on the outcome space. The process is Gaussian under $P$ when, for each finite set of times, the tuple of observations is almost everywhere measurable and its pushforward of $P$ is a Gaussian measure. A Gaussian law here is characterized by its real continuous linear projections having Gaussian laws, including degenerate ones.

## Idea

Checking one time at a time misses dependence. For example, a test using two times also constrains the distribution of their sum.

## Statements

- [Joint Gaussian laws at finite sets of times](joint-gaussian-laws-at-finite-sets-of-times.md) (`ProbabilityTheory.IsGaussianProcess`)

## In Mathlib

- [`ProbabilityTheory.HasIndepIncrements.isGaussianProcess`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Independence/Process/HasIndepIncrements/IsGaussianProcess.lean#L113 "ProbabilityTheory.HasIndepIncrements.isGaussianProcess"): for linearly ordered times with a least time and values in a second-countable real Banach space with its Borel σ-algebra, Gaussian one-time marginals, independent increments and an almost surely zero value at the least time give a Gaussian process.
