# Prime divisors of factorials

Let $p$ be prime and $n$ a natural number. Then $p$ divides $n!$ if and only if $p\le n$, where $n!$ is the product of the positive integers up to $n$ and $0!=1$.

## Idea

If the prime divides the product, it divides one of the factors, and that factor is at least the prime. Primality matters: $6$ divides $3!$ even though $6>3$.

## Statements

- [Which primes divide a factorial?](which-primes-divide-a-factorial.md) — `Nat.Prime.dvd_factorial`.

## In Mathlib

- [`Nat.Prime.coprime_factorial_of_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Prime/Factorial.lean#L40 "Nat.Prime.coprime_factorial_of_lt") — a prime above $n$ is coprime to $n!$.
