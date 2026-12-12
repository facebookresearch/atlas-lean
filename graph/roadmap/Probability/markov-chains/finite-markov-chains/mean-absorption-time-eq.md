# Mean absorption time as a solution of the first-step equation

Let `P` be a stochastic
matrix on `{0, …, M}`, `M ≠ 0`, whose endpoints `0` and `M` are absorbing, with
`P^t(i, 0) + P^t(i, M) → 1` for every state `i`. If `u` vanishes at `0` and `M` and solves
`u i = 1 + ∑_k P(i, k) u k` at every other state, then `meanAbsorptionTime P i = u i`.
