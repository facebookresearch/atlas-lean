# The exponent of a group

The exponent of a group $G$ is the least positive integer $e$ such that $g^e=1$ for every $g\in G$, if such an integer exists. If there is no such integer, the exponent is $0$ by convention. The same definition applies to any monoid: only multiplication and its identity are needed to form the powers. In particular the trivial group has exponent $1$, not $0$.

## Idea

The order of one element asks when its own powers return to the identity; the exponent asks for a single return time that works for every element. For instance, in a product of cyclic groups of orders $2$ and $4$, the fourth power kills both coordinates, while a generator in the second coordinate rules out any smaller positive common exponent. The group therefore has exponent $4$ although it has eight elements.

## Statements

- [The least common power that kills every element](the-least-common-power-that-kills-every-element.md) — `Monoid.exponent`.

## In Mathlib

- [`Monoid.exponent_dvd_iff_forall_pow_eq_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Exponent.lean#L205 "Monoid.exponent_dvd_iff_forall_pow_eq_one") — a natural number kills every element by powering precisely when it is a multiple of the exponent.
- [`Monoid.lcm_orderOf_eq_exponent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Exponent.lean#L351 "Monoid.lcm_orderOf_eq_exponent") — in particular for a finite group the exponent is the least common multiple of the orders of its elements.
