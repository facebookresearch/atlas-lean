# Absolute first moment of the deviation in one cycle

Let `U` be an array of independent
variables uniform on `[0, 1]` under a probability measure `μ`, and let `p z ∈ [0, 1]` for every
`z`. Writing `Z n = process p U z₀ n`, the deviation of the next generation from its conditional
mean satisfies `∫ |Z (n + 1) - Z n (1 + p (Z n))| ≤ √((∫ Z n) / 4)`.

## Sources

- P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Proofs, Eqs. (11)–(12) (the martingale difference `ε_n` and its conditional variance), https://doi.org/10.1007/s00285-017-1154-1.
