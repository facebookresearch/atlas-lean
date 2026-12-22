# Radical of an integer

For an integer $z$, its radical is the product in $\mathbb Z$ of the distinct positive prime factors of $|z|$, each taken once. For $z=0$ the finite prime-factor set used here is empty by convention, so the product is $1$, not $0$. The same empty product gives $1$ when $z=1$ or $z=-1$. The sign of $z$ does not affect the radical.

## Idea

For $z=-72$, the absolute value has factorization $2^3\cdot3^2$, so the radical is $2\cdot3=6$. Both primes contribute, even the one with even multiplicity: the radical forgets multiplicities, not just pairs of equal factors. This is different from removing square factors until a squarefree quotient remains.

## Statements

- [The integer radical from the prime factors of the absolute value](the-integer-radical-from-the-prime-factors-of-th.md) — `Int.radical_eq_prod_primeFactors`.

## In Mathlib

- [`Int.radical_natAbs_eq_radical`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Radical/NatInt.lean#L129 "Int.radical_natAbs_eq_radical") — taking the natural-number radical of the absolute value and casting back to the integers preserves the radical.
- [`Int.radical_eq_one_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Radical/NatInt.lean#L149 "Int.radical_eq_one_iff") — the only integers with radical one are those with absolute value at most one.
