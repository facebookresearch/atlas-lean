# The period of a point divides the order of its scalar

Let a monoid $M$ act on a set $X$. For $m\in M$ and $x\in X$, the period of $x$ under $m$ divides the order of $m$ in the natural numbers. The period is the least positive $k$ with $m^k\cdot x=x$, or zero if no such $k$ exists. Likewise the order is the least positive $k$ with $m^k=1$, or zero if there is none.

Source: Mathlib, [`MulAction.period_dvd_orderOf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Period.lean#L89 "MulAction.period_dvd_orderOf").
