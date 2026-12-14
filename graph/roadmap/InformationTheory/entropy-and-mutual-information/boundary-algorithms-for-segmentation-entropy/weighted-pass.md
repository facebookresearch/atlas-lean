# Weighted Pass

For any natural `n` and list of natural lengths, sum `−x ln x` for `x = k/n` over the
entries `k`, and return that sum paired with the entry count. Division is real and totalized
at zero; a zero weight contributes zero. When `n > 0` and the lengths sum to `n`, the weights
are probabilities and dividing the sum by `ln 2` gives their Shannon entropy in bits.
