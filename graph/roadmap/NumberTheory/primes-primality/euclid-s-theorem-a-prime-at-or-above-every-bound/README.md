# Euclid’s theorem: a prime at or above every bound

For each natural number $n$ (including zero), there is a prime natural number $p$ with $n\le p$. The bound is inclusive: if $n$ is prime, $p=n$ is allowed.

## Idea

Every prime at most $n$ divides the factorial $n!$, so none of them divides $n!+1$. Yet $n!+1$ is greater than one and has a prime divisor. It is the divisor, not necessarily the number $n!+1$ itself, that supplies a new prime.

## Statements

- [A prime at least as large as any given natural number](a-prime-at-least-as-large-as-any-given-natural-n.md) — `Nat.exists_infinite_primes`.

## In Mathlib

- [`Nat.not_bddAbove_setOfPred_prime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Prime/Infinite.lean#L47 "Nat.not_bddAbove_setOfPred_prime") — the set of primes has no upper bound.
- [`Nat.infinite_setOfPred_prime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/PrimeFin.lean#L27 "Nat.infinite_setOfPred_prime") — the same conclusion expressed as infinitude of the set of primes.
