# Divisors and divisor pairs

For a positive natural number $n$, its divisor antidiagonal is the finite set of ordered pairs $(a,b)$ of natural numbers with $ab=n$. At $n=0$ the set is defined to be empty, rather than the infinite set of solutions of $ab=0$.

## Idea

For $n=12$, choosing $a=3$ forces $b=4$. Choosing $a=4$ gives a different ordered pair. At $n=1$ this distinction disappears: the only pair is $(1,1)$.

## Statements

- [Ordered divisor pairs of a natural number](ordered-divisor-pairs-of-a-natural-number.md) — `Nat.divisorsAntidiagonal`.

## In Mathlib

- [`Nat.divisors`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Divisors.lean#L52 "Nat.divisors") — gives the finite set of possible first coordinates: the positive divisors of $n$, with the empty set at zero.
- [`Nat.mem_divisorsAntidiagonal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Divisors.lean#L125 "Nat.mem_divisorsAntidiagonal") — membership is equivalent to the product equation together with $n\ne0$.
