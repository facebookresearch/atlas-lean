# Validity of an encoded three-candidate weighted manipulation instance

For every bit
string `x`, `instanceValid x` is `true` exactly when the generic decoder reads `x` as some
`(S, T, p) : List (List ℕ × ℕ) × List ℕ × ℕ` in which every ranking of `S` is a permutation of
`[0, 1, 2]` and `p < 3` (`instanceValid_eq_true_iff`). It tests the decoded tuple, not
canonical bytes: `x` need not equal `bitEncode (S, T, p)`.
