# ICL equals BIC exactly for hard assignments

For a log-likelihood value `ℓ`, a dimension
`d`, a number `n` of observations and membership probabilities `t : Fin n → κ → ℝ` with
`0 ≤ t i k ≤ 1` for all `i` and `k`, `icl ℓ d n t = bic ℓ d n` if and only if every `t i k` is
`0` or `1`.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Selection of the optimal number of partitions (K)".
