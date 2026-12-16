# Abel means of a probability vector

If `P` is row-stochastic, `0 < u ≤ 1` and `v` is a
probability vector (`v ≥ 0` and `∑ i, v i = 1`), then so is `v ᵥ* (u • (1 - (1 - u) • P)⁻¹)`: its
entries are nonnegative and sum to `1`.

## Sources

- derived here, from `smul_inv_one_sub_smul_mem_rowStochastic`, as a row-stochastic matrix maps probability vectors to probability vectors (Mathlib's `nonneg_vecMul_of_mem_rowStochastic` and `vecMul_dotProduct_one_eq_one_rowStochastic`).
