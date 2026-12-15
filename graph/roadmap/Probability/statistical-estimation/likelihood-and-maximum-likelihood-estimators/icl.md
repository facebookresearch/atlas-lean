# Integrated completed likelihood criterion

For a log-likelihood value `ℓ`, a
parameter-space dimension `d`, a number `n` of observations and membership probabilities
`t : Fin n → κ → ℝ`, this is `bic ℓ d n - classificationEntropy t`.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Selection of the optimal number of partitions (K)" (ICL as BIC penalized by the entropy of the membership probabilities).
