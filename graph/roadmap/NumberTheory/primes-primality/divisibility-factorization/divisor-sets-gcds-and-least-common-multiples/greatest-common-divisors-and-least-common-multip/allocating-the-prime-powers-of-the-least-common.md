# Allocating the prime powers of the least common multiple

Let $a,b$ be positive integers. For each prime $p$ dividing either input, write $i$ and $j$ for its exponents in $a$ and $b$, taking a missing exponent to be zero. Put $p^{\max(i,j)}$ in a left product if $i\ge j$ and in a right product otherwise; an empty product is one. The left product times the right product equals the least common multiple of $a$ and $b$.

Source: Mathlib, [`Nat.factorizationLCMLeft_mul_factorizationLCMRight`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorization/LCM.lean#L71 "Nat.factorizationLCMLeft_mul_factorizationLCMRight").
