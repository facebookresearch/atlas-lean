# Comparing Bayes risk with and without the observation

For a nonnegative extended loss, an experiment kernel $P$ and a prior measure (not necessarily a probability measure), risk increase on discarding the observation is the Bayes risk of the experiment followed by the one-point discard kernel minus the Bayes risk of $P$, computed in $[0,\infty]$ with truncated subtraction, so it is $0$ whenever the Bayes risk of $P$ is infinite.

Source: Mathlib, [`ProbabilityTheory.riskIncrease`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Decision/Risk/RiskIncrease.lean#L53 "ProbabilityTheory.riskIncrease").
