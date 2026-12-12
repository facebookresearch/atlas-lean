# Mean-dependent part of a negative binomial block log-likelihood

For a size `θ`, a block
of `N` counts with sum `S` and a mean `μ`,
`nbBlockLogLik θ N S μ = S log (μ / (θ + μ)) + θ N log (θ / (θ + μ))`, with `log 0 = 0` and
division by `0` read as `0`.

## Sources

- H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods, "Generalized likelihood-ratio test for change-points", block terms of `GLR_{NB,m}`.
