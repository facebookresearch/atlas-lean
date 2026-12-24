# Counting ordered factorizations of a squarefree number

Let $n$ be a squarefree natural number (no prime square divides it), and let $d\ge0$ be a natural number. Write $\omega(n)$ for the number of distinct prime divisors of $n$. The number of ordered $d$-tuples of natural numbers whose product is $n$ is $d^{\omega(n)}$. Factors equal to $1$ are allowed. With $d=0$ the empty tuple has product one, and $0^0=1$.

## Idea

Each prime divisor must go to exactly one position. For $n=30$ and $d=2$ there are two choices for each of $2,3,5$, hence eight ordered pairs. Repeating a prime would invalidate this count: different copies could land in different factors.

## Statements

- [Assigning prime divisors to labelled factors](assigning-prime-divisors-to-labelled-factors.md) — `Nat.card_finMulAntidiag_of_squarefree`.

## In Mathlib

- [`Nat.finMulAntidiag`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Antidiag/Nat.lean#L58 "Nat.finMulAntidiag") — defines the finite set of ordered tuples with positive product $n$ and takes the set to be empty at $n=0$.
