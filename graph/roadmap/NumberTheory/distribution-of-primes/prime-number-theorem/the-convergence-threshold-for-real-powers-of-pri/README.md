# The convergence threshold for real powers of primes

For a real number $r$, the family $(p^r)_{p\text{ prime}}$ is summable in $\mathbb R$ if and only if $r<-1$.

## Idea

For $r<-1$ there is a convergent comparison sum over all positive integers. The boundary is subtler: even after keeping only primes, the reciprocal sum is not finite.

## Statements

- [When a real power is summable over primes](when-a-real-power-is-summable-over-primes.md) — `Nat.Primes.summable_rpow`.

## In Mathlib

- [`Nat.Primes.not_summable_one_div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/SumPrimeReciprocals.lean#L124 "Nat.Primes.not_summable_one_div") — divergence at exponent minus one.
