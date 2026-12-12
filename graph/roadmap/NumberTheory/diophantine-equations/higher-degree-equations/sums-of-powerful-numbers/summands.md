# Summands

The set of the four numbers `(u - v) ^ 6`, `12 * u ^ 5 * v`, `40 * u ^ 3 * v ^ 3` and
`12 * u * v ^ 5`, where `-` is truncated subtraction on `ℕ`. For `v ≤ u` the four terms, counted
with multiplicity, add up to `(u + v) ^ 6`, because `(u + v) ^ 6 - (u - v) ^ 6` is twice the sum
of the odd-index terms `6 u ^ 5 v`, `20 u ^ 3 v ^ 3` and `6 u v ^ 5` of the binomial expansion.
When the four numbers are distinct, the `Finset` has the same sum.
When a positive term is repeated, the sum is smaller: at `u = v = 1` two of them are `12`, so the
`Finset` has three elements and sums to `52`, not `64`.
For `0 < v` and `1000 * v ≤ u`, as in the family used below, the four numbers are distinct, so the
set has four elements.
