# Data for solving nonzero scalar equations

Let $A$ be an additive monoid with identity $0_A$. Let $S$ be a set with a distinguished element $0_S$ and a specified scalar operation $(s,x)\mapsto s\cdot x$ from $S\times A$ to $A$. A division structure for this operation chooses a function $d:A\times S\to A$. For every $a\in A$ it satisfies $d(a,0_S)=0_A$ and, whenever $s\ne0_S$, $s\cdot d(a,s)=a$. Neither an inverse operation on $S$ nor uniqueness of the solution is required.

Source: Mathlib, [`DivisibleBy`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Divisible.lean#L90 "DivisibleBy").
