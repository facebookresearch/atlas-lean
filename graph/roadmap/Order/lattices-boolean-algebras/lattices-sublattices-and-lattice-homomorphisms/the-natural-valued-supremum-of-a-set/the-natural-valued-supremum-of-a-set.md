# The natural-valued supremum of a set

Let $S$ be a set of natural numbers. Its natural-valued supremum is the least natural number $b$ such that $a\le b$ for every $a\in S$, if such a number exists. If no natural number bounds $S$ above, the operation returns zero by convention. For the empty set the bound condition holds for every natural number, so its least upper bound is zero.

## Sources

- Mathlib, [the natural-number supremum operation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Lattice/Nat.lean#L33 "Nat.instSupSet").
