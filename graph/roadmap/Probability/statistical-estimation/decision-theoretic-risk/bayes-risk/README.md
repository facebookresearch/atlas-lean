# Bayes risk

For a nonnegative extended loss, a parameter-to-observation kernel and a prior measure, Bayes risk is the infimum of average risk over all Markov kernels from observations to decisions.

## Idea

The infimum compares rules using a common prior. It need not be attained by a particular estimator, which is a separate existence question.

## Statements

- [Infimum of prior-averaged risk](infimum-of-prior-averaged-risk.md) (`ProbabilityTheory.bayesRisk`)

## In Mathlib

- [The bound supplied by any Markov estimator's average risk (`ProbabilityTheory.bayesRisk_le_avgRisk`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Decision/Risk/Basic.lean#L55 "ProbabilityTheory.bayesRisk_le_avgRisk").
- [A countable-space expression for Bayes risk (`ProbabilityTheory.bayesRisk_countable`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Decision/Risk/Countable.lean#L49 "ProbabilityTheory.bayesRisk_countable").
