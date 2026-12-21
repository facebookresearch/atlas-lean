# The measure conditioned on an event

For a measure $μ$ and a set $S$, Mathlib conditions on $S$ by restricting $μ$ to $S$ and scaling the result by the reciprocal of $μ(S)$. This reciprocal is in the extended nonnegative reals: the inverse of zero is infinity and the inverse of infinity is zero. The definition does not assume the mass is finite and positive.

## Idea

For an event of positive finite mass, one unit of conditional mass represents the entire restricted measure. This normalization is different from simply discarding the complement.

## Statements

- [Normalizing a measure on an event](normalizing-a-measure-on-an-event.md) (`ProbabilityTheory.cond`)
