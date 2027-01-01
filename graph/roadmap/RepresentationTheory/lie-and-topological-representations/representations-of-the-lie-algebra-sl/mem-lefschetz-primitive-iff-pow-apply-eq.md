# Primitive vectors are those killed by `L ^ m`, `m = max(0, n - k + 1)`

For a Lefschetz pair
`L`, `Λ` of length `2 n` for `grade` over a division ring `K` of characteristic zero and
`x ∈ grade k` (`k : ℤ`), `x` is primitive (`Λ x = 0`) if and only if `L ^ m x = 0`, where
`m = (n - k + 1).toNat = max(0, n - k + 1)`, the subtraction taken in `ℤ`. For `k ≤ n` this is
`L ^ (n - k + 1) x = 0`; for `k > n` the exponent is `0`, so `L ^ m` is the identity and both
sides say `x = 0`.
