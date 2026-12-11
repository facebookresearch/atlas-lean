# Closed form of the empirical entropy

For a family `f : ι → α` over a finite index type
with `N = |ι|` members and `r(z) = #{i | f i = z}`,
`-∑_z (r(z) / N) log (r(z) / N) = log N - countLogCount f / N`, the sum running over the values
that occur, with the natural logarithm. For `N = 0` both sides are `0` (Lean's `log 0 = 0` and
`x / 0 = 0`).

## Sources

- N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the displayed expansion of `H(A)` before Equation (1)).
