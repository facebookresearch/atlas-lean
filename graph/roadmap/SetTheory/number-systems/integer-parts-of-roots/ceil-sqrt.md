# Ceiling square root of a natural number

For a natural number $n$, let $s = \lfloor \sqrt{n} \rfloor$ be its integer square root, the largest natural number whose
square is at most $n$. The *ceiling square root* $\lceil \sqrt{n} \rceil$ of $n$ is $s$ if $s^2 = n$, and $s + 1$
otherwise; for instance $\lceil \sqrt{0} \rceil = 0$, $\lceil \sqrt{2} \rceil = 2$ and $\lceil \sqrt{4} \rceil = 2$.
It is the least natural number whose square is at least $n$
([The ceiling square root of $n$ is at most $k$ exactly when $n \le k^2$](ceil-sqrt-le-iff.md)), that is, the ceiling of
the [real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md) of $n$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the integer square root $s$ of $n$ as the natural number with $s^2 \le n < (s + 1)^2$: `Nat.sqrt_le'` and `Nat.lt_succ_sqrt'`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Sqrt.lean#L30-L32.
