# An upper bound for primes in an interval

Let $a,k,n$ be natural numbers with $1\le a\le k$. Write $\pi(x)$ for the number of primes at most $x$ and $\varphi(a)$ for the number of residues modulo $a$ coprime to $a$. Then

$$\pi(k+n)\le \pi(k)+\varphi(a)\bigl(\lfloor n/a\rfloor+1\bigr).$$

## Idea

Beyond $k$, a prime cannot divide $a$. Only the reduced residue classes modulo $a$ can contribute, and each complete block of $a$ consecutive integers visits each class once.

## Statements

- [Bounding the increase of the prime count by a totient](bounding-the-increase-of-the-prime-count-by-a-to.md) — `Nat.primeCounting_add_le`.

## In Mathlib

- [`Nat.primeCounting`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/PrimeCounting.lean#L57 "Nat.primeCounting") — the counting function including its upper endpoint.
