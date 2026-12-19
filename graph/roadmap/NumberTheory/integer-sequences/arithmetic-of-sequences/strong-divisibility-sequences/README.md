# Strong divisibility sequences

A sequence of natural numbers $(u_n)_{n\ge0}$ has strong divisibility if $\gcd(u_a,u_b)=u_{\gcd(a,b)}$ for all natural $a,b$, including zero. Here $\gcd$ is the nonnegative greatest common divisor, with $\gcd(0,0)=0$.

## Idea

The common part of two terms can be read from their indices. For example, a common index $d$ that divides both indices provides a term $u_d$ to compare with both terms.

## Statements

- [Preservation of greatest common divisors](preservation-of-greatest-common-divisors.md) — `Nat.IsStrongDvdSequence`.

## In Mathlib

- [`Nat.IsStrongDvdSequence.isDvdSequence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/DvdSequence.lean#L86 "Nat.IsStrongDvdSequence.isDvdSequence") — strong divisibility implies ordinary divisibility.
