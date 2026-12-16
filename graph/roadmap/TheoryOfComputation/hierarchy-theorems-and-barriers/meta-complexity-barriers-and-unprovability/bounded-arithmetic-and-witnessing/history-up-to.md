# History Up To

The history after `i` moves when the falsifier answers `answer j` at move `j`: for each
move `j < i`, index `2 * j` holds the truthifier's element, the value of its term at `x = n₀`
and the earlier history (or `n₀` when `j ≥ τ.length`), and index `2 * j + 1` holds `answer j`;
so when `i > τ.length` the later pairs are `(n₀, answer j)`, not played moves. Entries with index
`≥ 2 * i` are `n₀`.
