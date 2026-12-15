# Invertible matrices over `𝔽₂` are products of at most `N²` transvections

Let `n` be a
finite type of cardinality `N`. Every matrix `M : Matrix n n (ZMod 2)` with `det M ≠ 0` is a
product of at most `N²` transvections, each the identity matrix plus one entry `c ∈ 𝔽₂` at an
off-diagonal position. For `c = 1` and the position `(i, j)`, it maps the column vector `x` to the
vector `x'` with `x'ᵢ = xᵢ + xⱼ` and `x'ₘ = xₘ` for `m ≠ i`: a controlled-NOT gate with control bit
`j` and target bit `i`.

## Sources

- derived here from `exists_list_transvec_mul_diagonal_mul_list_transvec_length_le`: the diagonal factor has determinant `det M`, which is nonzero, so each of its diagonal entries is `1`.
