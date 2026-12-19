# Moran's lower bound for the fixation probability

Let `ξ` make the binomial chain on
`{0, …, N}` absorbing (`MathlibExt.Probability.BinomialChain.IsAbsorbing`), let `0 < γ < 1`, and
suppose `i / (i + (N - i) γ) ≤ ξ i` at every interior state `0 < i < N`: the chain selects for the
first type at least as strongly as the Wright–Fisher chain with constant fitness ratio `γ`. Then
with `ρ = e^{-2(1-γ)}`, `(1 - ρ^i) / (1 - ρ^N) ≤ fixationProb N ξ i` for every state `i`.

## Sources

- T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, J. Math. Biol. 76 (2018), 1–35, Theorem 4 (lower bound), proved there by optional stopping; derived here without optional stopping, by comparing the subharmonic function `(1 - ρ^j) / (1 - ρ^N)` with the fixation probability (`Matrix.le_sum_limUnder_pow_apply_mul_of_subharmonic`).
