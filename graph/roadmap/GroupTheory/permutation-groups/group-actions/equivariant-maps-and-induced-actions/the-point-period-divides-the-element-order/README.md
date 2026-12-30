# The point period divides the element order

Let a monoid $M$ act on a set $X$. For $m\in M$ and $x\in X$, the period of $x$ under $m$ divides the order of $m$ in the natural numbers. The period is the least positive $k$ with $m^k\cdot x=x$, or zero if no such $k$ exists. Likewise the order is the least positive $k$ with $m^k=1$, or zero if there is none.

## Idea

A power that is the identity returns every point to its starting position. An individual point may return sooner: a transposition has order two but fixes each letter outside its swapped pair after just one step.

Source: Mathlib, [`MulAction.period_dvd_orderOf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Period.lean#L89 "MulAction.period_dvd_orderOf").

## Statements

- [The period of a point divides the order of its scalar](divisibility.md)
- [A point has period one exactly when it is fixed](fixed-point-period.md) — identifies the smallest positive period in the divisibility statement.
