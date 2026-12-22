# Cassini’s identity at integer indices

Let $F_n$ be the integer-indexed Fibonacci sequence, with $F_0=0$, $F_1=1$ and $F_{n+2}=F_{n+1}+F_n$ for all integers $n$. Write $|n|$ for the absolute value. Then

$$F_{n+1}F_{n-1}-F_n^2=(-1)^{|n|}.$$

## Idea

Write the three neighbouring terms in a two-by-two matrix with $F_n$ on its other diagonal. A recurrence step reverses the sign of its determinant rather than changing its size.

## Statements

- [Alternating determinant of neighbouring Fibonacci terms](alternating-determinant-of-neighbouring-fibonacc.md) — `Int.fib_succ_mul_fib_pred_sub_fib_sq`.

## In Mathlib

- [`Int.fib_neg_natCast`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/Fib/Basic.lean#L49 "Int.fib_neg_natCast") — the signs of negative-index Fibonacci terms.
