# Growth two pow

The growth condition of `uncoveredCountNotLittleO` holds for `n k = 2 ^ k` with `ε = 1 / 4`:
`(1 + 1 / 4) k log k < 2 ^ k` for all `k ≥ 1`. It uses `log k ≤ k - 1`
(`Real.log_le_sub_one_of_pos`) and `5 k² < 4 · 2 ^ k + 5 k`
(`five_mul_sq_lt_four_two_pow_add`).
