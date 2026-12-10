# Chernoff bound for the Poisson-binomial upper tail

Let `pᵢ ∈ [0, 1]` and `t ≥ 0`. At
any integer cutoff `n ≥ (1 + t) ∑ pᵢ`, the exact upper tail is at most
`exp (-rate (∑ pᵢ) t)`, where `rate l t = l ((1 + t) log (1 + t) - t)`. The proof tilts by
`log (1 + t)`; it uses neither a Poisson approximation nor an asymptotic regime.
