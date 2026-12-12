# Profile negative binomial log-likelihood of a block

For a size `θ` and a block of `N`
counts with sum `S`, `nbProfileLogLik θ N S = nbBlockLogLik θ N S (S / N)`, that is
`S log ((S / N) / (θ + S / N)) + θ N log (θ / (θ + S / N))`, with `log 0 = 0` and division by
`0` read as `0`.

## Sources

- H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods, "Generalized likelihood-ratio test for change-points", block terms of `GLR_{NB,m}`.
