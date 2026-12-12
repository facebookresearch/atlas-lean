# Division by offset-diagonal means

For a real matrix `A` indexed by `Fin n` and a set `V`
of indices, `divOffsetMean A V i j = A i j / offsetMean A V |i - j|`, where `|i - j|` is
`((j : ℤ) - i).natAbs`. Lean convention: an entry is `0` when its offset mean is `0`.

## Sources

- Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results, "Compartmentalization", paragraph 2 and Fig 3a (observed maps divided by expected).
