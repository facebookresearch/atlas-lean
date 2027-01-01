# The least prime factor does not exceed its cofactor

Let $n$ be a positive integer that is not prime. For $n>1$, let $p$ be
the least prime divisor of $n$. For $n=1$, set $p=1$. Then

$$
p\leq \frac{n}{p}.
$$

The quotient is an integer. When $n=1$, both sides equal $1$.

## Sources

- Mathlib, [`Nat.minFac_le_div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Prime/Defs.lean#L346-L359), with the [least-factor convention at one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Prime/Defs.lean#L216-L227) and [divisibility and primality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Prime/Defs.lean#L282-L287).
