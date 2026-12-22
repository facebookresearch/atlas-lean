# Greatest common divisors and least common multiples

Let $a,b$ be positive integers. For each prime $p$ dividing either input, write $i$ and $j$ for its exponents in $a$ and $b$, taking a missing exponent to be zero. Put $p^{\max(i,j)}$ in a left product if $i\ge j$ and in a right product otherwise; an empty product is one. The left product times the right product equals the least common multiple of $a$ and $b$.

## Idea

For $12=2^2\cdot3$ and $18=2\cdot3^2$, the left product supplies $4$ and the right supplies $9$, giving $36$. Assigning ties to the left matters: when both inputs are $5$, only one side should supply the prime.

## Statements

- [Allocating the prime powers of the least common multiple](allocating-the-prime-powers-of-the-least-common.md) — `Nat.factorizationLCMLeft_mul_factorizationLCMRight`.

## In Mathlib

- [`Nat.coprime_factorizationLCMLeft_factorizationLCMRight`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorization/LCM.lean#L60 "Nat.coprime_factorizationLCMLeft_factorizationLCMRight") — the two allocated factors are coprime.
- [`PNat.gcd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/PNat/Prime.lean#L49 "PNat.gcd") — defines the greatest common divisor within the positive natural numbers.
- [`PNat.lcm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/PNat/Prime.lean#L54 "PNat.lcm") — defines the least common multiple within the positive natural numbers.
