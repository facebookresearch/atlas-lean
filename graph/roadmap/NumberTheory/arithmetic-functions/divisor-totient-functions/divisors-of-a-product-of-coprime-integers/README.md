# Divisors of a product of coprime integers

For a natural number $u>0$, let $D(u)$ be its finite set of positive divisors, and put $D(0)=\varnothing$. If $m,n$ are natural numbers with $\gcd(m,n)=1$, multiplication $(a,b)\mapsto ab$ maps $D(m)\times D(n)$ bijectively onto $D(mn)$.

## Idea

For $m=4$ and $n=9$, the divisor $18$ of $36$ can only come from $2\cdot9$: every factor of two must come from the first coordinate and every factor of three from the second.

## Statements

- [Unique factorisation of a divisor across coprime factors](unique-factorisation-of-a-divisor-across-coprime.md) — `Nat.Coprime.divisors_mul`.

## In Mathlib

- [`Nat.divisors_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/NatDivisors.lean#L28 "Nat.divisors_mul") — without coprimality, the products still give every divisor, but need not be unique.
