# Mean along an offset diagonal over admissible indices

For a real matrix `A` indexed by
`Fin n`, a set `V` of indices and an offset `s : ℕ`,
`offsetMean A V s = S / N`, where `S = ∑ (i, j) ∈ offsetPairs V s, A i j` and
`N = #(offsetPairs V s)`: the mean of
`A i j` over `i, j ∈ V` with `j = i + s`. Lean convention: it is `0` when no such pair exists.

## Sources

- Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results, "Contacts-vs-distance & expected", paragraphs 1–2 (contact frequency averaged at each genomic separation over valid bin pairs).
