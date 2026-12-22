# Removing earlier contributions from a family

Let $I$ be a preorder with finite enumerations of its lower rays. Let $A$ be a generalized Boolean algebra, a distributive lattice with bottom and relative complements. For $a,b\in A$, write $a\setminus b$ for the complement of $a\wedge b$ in the interval from bottom to $a$. For a family $f:I\to A$, its disjoint refinement at $i\in I$ is $f(i)\setminus\bigvee_{j<i} f(j)$: the join ranges over strict predecessors and is bottom when there are none.

## Sources

- Mathlib, [`disjointed`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Disjointed.lean#L63 "disjointed").
