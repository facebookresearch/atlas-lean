# Limit Average Payoff

Limit-average payoff of a state sequence `s₀ s₁ …` for player `i`: the liminf over `n` of
`(1/n) ∑_(j<n) r_i(s_j)`, the average of the first `n` rewards.

Averages are in `ℝ` with rewards coerced; the `n = 0` average is `0` and the
liminf is in `EReal`.
