# Invariant vectors of a stochastic matrix with a unique stationary distribution

Let `P`
be a row-stochastic matrix over a finite type `S`, and `κ` a vector such that every vector `u`
with `u ≥ 0`, `∑_s u s = 1` and `u ᵥ* P = u` equals `κ`. Then every real vector `v` with
`v ᵥ* P = v` equals `(∑_s v s) • κ`.

## Sources

- derived here. Compare `MathlibExt.Probability.CesaroLimit.tendsto_inv_smul_sum_range_pow`, from which it also follows.
