# Entry deletion along a labelling

For labels `ℓ i j : E` of the entries of a matrix `A`
and a set `P` of labels, `A.deleteEntries ℓ P` is the matrix whose `(i, j)` entry is `A i j` if
`ℓ i j ∉ P` and `0` if `ℓ i j ∈ P`.

## Sources

- Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 5, definition of `B₋ₚ` before Theorem 5.1, where the entry `B i j` carries the label `(j, i)`.
