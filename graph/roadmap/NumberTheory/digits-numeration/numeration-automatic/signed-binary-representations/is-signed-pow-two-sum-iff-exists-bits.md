# Binary encoding of signed power-of-two sums

Let `m`, `s` and `t` be natural numbers,
and set `L = t + 1 - s` using truncated natural subtraction. An integer `n` is a signed
power-of-two sum on the exponents `s ≤ j ≤ t`, with coefficients in `{-1, m}`, if and only if
there exists a natural number `k < 2 ^ L` such that
`n = 2 ^ s * ((m + 1) * k - (2 ^ L - 1))` in the integers. The binary digits of `k` select the
exponents with coefficient `m`; `L = 0` also covers the empty interval.
