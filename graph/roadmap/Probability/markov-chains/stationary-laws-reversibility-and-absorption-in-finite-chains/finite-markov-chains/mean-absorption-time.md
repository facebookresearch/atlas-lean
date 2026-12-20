# Mean absorption time

For a stochastic matrix `P` on `{0, …, M}` and a state `i`, the
series `∑_{t ≥ 0} (1 - P^t(i, 0) - P^t(i, M))` (Lean's `tsum`, `0` when the series does not
converge). When `M ≥ 1`, the endpoints `0` and `M` are absorbing and `τ` is the first time at
which the chain is at an endpoint, the term of index `t` is read as `P_i(τ > t)`, so that the series
is the tail-sum formula for the mean `E_i[τ]` of the absorption time of the chain started at `i`.
