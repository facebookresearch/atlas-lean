# Simultaneous congruence modulo pairwise coprime moduli

For natural numbers $a,b$ and a finite sequence of pairwise coprime natural moduli $m_i$, the congruence $a\equiv b\pmod{\prod_i m_i}$ holds if and only if $a\equiv b\pmod {m_i}$ for every index $i$. An empty product is one, and congruence modulo zero means equality.

## Idea

A difference divisible by each of several coprime moduli is divisible by their product. This is the uniqueness side of the Chinese remainder theorem: two compatible solutions cannot give different classes modulo the product.

## Statements

- [The solution class modulo the product](the-solution-class-modulo-the-product.md) — `Nat.modEq_list_prod_iff`.

## In Mathlib

- [`Nat.modEq_iff_dvd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/ModEq.lean#L111 "Nat.modEq_iff_dvd") — natural congruence as divisibility of the integer difference.
- [`Int.natCast_modEq_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/ModEq.lean#L92 "Int.natCast_modEq_iff") — comparison with congruence after casting to integers.
