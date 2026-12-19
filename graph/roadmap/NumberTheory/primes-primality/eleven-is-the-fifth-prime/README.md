# Eleven is the fifth prime

Write $p_i$ for the prime at index $i$ in the increasing enumeration of natural-number primes, starting at index zero. Then $p_4=11$.

## Idea

The indexing starts at two, not at one: $p_0=2$. Below eleven the even candidates after two drop out, as does nine, leaving four earlier primes.

## Statements

- [Index four in the increasing prime enumeration](index-four-in-the-increasing-prime-enumeration.md) — `Nat.nth_prime_four_eq_eleven`.

## In Mathlib

- [`Nat.exists_infinite_primes`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Prime/Infinite.lean#L35 "Nat.exists_infinite_primes") — unboundedness guarantees that the increasing enumeration continues past every finite prefix.
