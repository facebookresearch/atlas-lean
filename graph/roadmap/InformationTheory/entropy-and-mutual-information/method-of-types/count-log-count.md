# Count-log-count sum of a finite family

For a family `f : ι → α` over a finite index
type, write `r(z) = #{i | f i = z}` for the number of indices with value `z`. Then
`countLogCount f = ∑_{z ∈ f(ι)} r(z) log r(z)`, the sum running over the values that occur, with
the natural logarithm. An empty family gives `0`.

## Sources

- N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the terms `r^A(z) log r^A(z)` in the expansion of `H(A)` before Equation (1)).
