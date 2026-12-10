# Chebyshev bound for one cycle of size-dependent splitting

Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ`, let `p z ∈ [0, 1]`
for every `z`, and let `c > 0`. Writing `Z n = process p U z₀ n`, the probability that
`|Z (n + 1) - Z n (1 + p (Z n))| ≥ c` is at most `2 ^ n z₀ / (4 c ^ 2)`.

## Sources

- P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Proofs, Eqs. (11)–(12) (the martingale difference `ε_n` and its conditional variance), https://doi.org/10.1007/s00285-017-1154-1.
