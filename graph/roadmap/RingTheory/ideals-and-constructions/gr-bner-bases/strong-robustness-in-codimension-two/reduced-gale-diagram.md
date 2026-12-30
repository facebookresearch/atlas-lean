# Reduced Gale diagram in codimension two

Let `n ≥ 2` and let `A ∈ ℤ^{(n-2)×n}` have
rank `n - 2` over `ℚ`. Let `B ∈ ℤ^{n×2}` be such that every integer vector `z ∈ ℤⁿ` with
`A z = 0` has exactly one expression `z = B c` with `c ∈ ℤ²`, and assume that each row
`bᵢ = (xᵢ, yᵢ)` of `B` is nonzero. The reduced Gale diagram for this choice of `B` is the list,
indexed by `i ∈ Fin n`, of the vectors `(-yᵢ, xᵢ) / gcd(|xᵢ|, |yᵢ|)`, where the greatest common
divisor (`Int.gcd`) is positive; the divisions are exact.

The value depends only on `B`. The hypotheses `n ≥ 2`, the rank of `A`, the unique expression
property of `B` and the nonzero rows are kept as arguments, named with a leading underscore, so
that the definition is used only in this setting.

## Sources

- [S. Sullivant, *Strongly robust toric ideals in codimension 2* (§1, p. 2, Gale transform; §2, pp. 3-4, reduced Gale configuration)](<https://arxiv.org/abs/1610.07476v2>); published as [S. Sullivant, *Strongly robust toric ideals in codimension 2*, J. Algebr. Stat. 10 (2019), no. 1, 128-136 (§2) (not read; unverified)](<https://doi.org/10.18409/jas.v10i1.62>).
