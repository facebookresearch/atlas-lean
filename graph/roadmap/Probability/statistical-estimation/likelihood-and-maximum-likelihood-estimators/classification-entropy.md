# Classification entropy of membership probabilities

For membership probabilities
`t : Fin n → κ → ℝ` of `n` observations in the components of a finite set `κ`, this is
`∑ i, ∑ k, -t i k * log (t i k)`, written with `Real.negMulLog`; a term with `t i k = 0` is `0`.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Selection of the optimal number of partitions (K)" (the entropy of the posterior membership probabilities `p(z_i | X, θ̂, k)`).
