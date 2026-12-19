# A binomial bound under a prime-free interval

Let $n$ be a natural number greater than $2$. Suppose every prime greater than $n$ is greater than $2n$. Then

$$\binom{2n}{n}\le (2n)^{\lfloor\sqrt{2n}\rfloor}\,4^{\lfloor 2n/3\rfloor}.$$

## Idea

The middle coefficient compares the products on the two sides of $n$. A prime between $n$ and $2n$ would occur in the numerator but not the denominator. This estimate measures what is left without those primes.

## Statements

- [Bounding the middle coefficient without a prime in the upper half](bounding-the-middle-coefficient-without-a-prime.md) — `centralBinom_le_of_no_bertrand_prime`.

## In Mathlib

- [`Nat.exists_prime_lt_and_le_two_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Bertrand.lean#L225 "Nat.exists_prime_lt_and_le_two_mul") — bertrand’s postulate with the upper endpoint included.
