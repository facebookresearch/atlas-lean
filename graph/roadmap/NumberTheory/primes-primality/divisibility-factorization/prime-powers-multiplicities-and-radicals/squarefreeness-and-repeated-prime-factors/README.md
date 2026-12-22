# Squarefreeness and repeated prime factors

Let $n$ be a nonzero natural number. It is squarefree, meaning that no square of a prime divides it, if and only if its list of prime factors counted with multiplicity contains no repeated entry. The list for $1$ is empty. The nonzero hypothesis is needed: the list for $0$ is also empty, but every prime square divides $0$.

## Idea

The set of prime divisors does not distinguish $6$ from $12$: both have $2$ and $3$. The lists do: $2,3$ versus $2,2,3$. The repeated entry records a square divisor.

## Statements

- [Squarefreeness from the list of prime factors](squarefreeness-from-the-list-of-prime-factors.md) — `Nat.squarefree_iff_nodup_primeFactorsList`.

## In Mathlib

- [`Nat.squarefree_iff_prime_squarefree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Squarefree.lean#L46 "Nat.squarefree_iff_prime_squarefree") — A natural number is squarefree exactly when no prime square divides it. This equivalence also applies at zero, which is not squarefree.
