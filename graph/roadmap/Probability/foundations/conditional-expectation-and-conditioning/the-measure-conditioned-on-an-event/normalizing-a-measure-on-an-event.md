# Normalizing a measure on an event

For a measure $μ$ and a set $S$, Mathlib conditions on $S$ by restricting $μ$ to $S$ and scaling the result by the reciprocal of $μ(S)$. This reciprocal is in the extended nonnegative reals: the inverse of zero is infinity and the inverse of infinity is zero. The definition does not assume the mass is finite and positive.

Source: Mathlib, [`ProbabilityTheory.cond`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/ConditionalProbability.lean#L75 "ProbabilityTheory.cond").
