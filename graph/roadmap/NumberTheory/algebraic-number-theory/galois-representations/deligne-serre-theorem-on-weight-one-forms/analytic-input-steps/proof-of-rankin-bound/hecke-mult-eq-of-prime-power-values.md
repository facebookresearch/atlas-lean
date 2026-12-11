# `heckeMult` is the prime-power extension of `heckeSeq`

For `n ≠ 0`, `heckeMult a b n` is
the value at `n` of the multiplicative arithmetic function `ArithmeticFunction.ofPrimePowerValues`
that takes the value `heckeSeq (a p) (b p) r` at `p ^ r`, for every prime `p` and `r ≠ 0`. At `0`
the two differ: `heckeMult a b 0 = 1`, while an arithmetic function vanishes at `0`.
