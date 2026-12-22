# A consecutive-factor test for binomial divisibility

Let $p$ be a prime and $n,k\in\mathbb N$ with $n<p$ and $n\le k$. Then $p\mid\binom{k}{n}$ if and only if there is an integer $i$ with $0\le i<n$ and $p\mid k-i$. For $n=0$ there is no such $i$.

## Idea

The factorial $n!$ in the denominator contains no multiple of $p$. This leaves a block of $n$ consecutive numerator factors to inspect.

## Statements

- [Detecting a prime factor in the numerator block](detecting-a-prime-factor-in-the-numerator-block.md) — `Nat.Prime.dvd_choose_iff`.

## In Mathlib

- [`Nat.Prime.dvd_choose_self`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Dvd.lean#L38 "Nat.Prime.dvd_choose_self") — the special case in row p, away from its ends.
