# A matrix that depends only on the offset normalizes to one

Let
`A i j = t |j - i|` for all `i, j`, with `|j - i| = ((j : ℤ) - i).natAbs`. If `i ∈ V`, `j ∈ V`
and `t |j - i| ≠ 0`, then `divOffsetMean A V i j = 1`.

## Sources

- Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results, "Contacts-vs-distance & expected", paragraph 1 (dividing out the distance-dependent trend).
