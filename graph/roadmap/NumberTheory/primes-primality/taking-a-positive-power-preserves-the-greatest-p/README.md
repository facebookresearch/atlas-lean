# Taking a positive power preserves the greatest prime factor

For any natural $n$ and positive natural $k$, $P(n^k)=P(n)$, where $P$ returns the greatest prime divisor of an integer greater than one and has $P(0)=0$, $P(1)=1$.

## Idea

Think of a factorisation as a multiset: a positive power changes how often each prime occurs, but not which primes appear. This applies to the smallest factor as well.

## Statements

- [The largest-prime-factor function on powers](the-largest-prime-factor-function-on-powers.md) — `Nat.maxPrimeFac_pow`.

## In Mathlib

- [`Nat.pow_minFac`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Prime/Pow.lean#L21 "Nat.pow_minFac") — the parallel invariance for the least prime factor.
