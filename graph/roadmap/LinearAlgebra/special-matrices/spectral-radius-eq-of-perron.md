# Spectral radius from a Perron–Frobenius eigenpair

Let `K` be a real square matrix, with
rows and columns indexed by a nonempty finite type, whose entries are nonnegative. If a real
`r > 0` and a vector `v` with every `v i > 0` satisfy `K v = r v`, and every complex number `μ`
with `det (μ I - K_ℂ) = 0` has `‖μ‖ ≤ r`, where `K_ℂ` is `K` with its entries read as complex
numbers and `I` is the identity matrix, then the spectral radius of `K`,
`spectralRadius ℂ (K.map (algebraMap ℝ ℂ))`, is `r` (as `ENNReal.ofReal r`).
`Matrix.IsIrreducible.perron_frobenius` gives such `r` and `v` for every irreducible `K`.

## Sources

- standard; not stated in the cited source.
