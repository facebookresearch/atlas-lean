# Value of the leading half of a base expansion

If `b ≥ 2` and `m` has `k + 1` base-`b` digits, dividing `m` by `b ^ ((k + 1) / 2)`
gives the value of the first `k / 2 + 1` digits. Counting from the most significant end,
digit `k - i` contributes its value times `b ^ (k / 2 - i)`.
