# ICL as BIC plus the sum of `t log t`

For a log-likelihood value `ℓ`, a dimension `d`,
a number `n` of observations and membership probabilities `t : Fin n → κ → ℝ`,
`icl ℓ d n t = bic ℓ d n + ∑ i, ∑ k, t i k * log (t i k)`.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Selection of the optimal number of partitions (K)".
