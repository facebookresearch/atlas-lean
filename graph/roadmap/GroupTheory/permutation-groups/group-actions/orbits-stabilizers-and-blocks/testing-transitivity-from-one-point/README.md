# Testing transitivity from one point

Let $G$ be a group acting on $X$, and choose $a\in X$. The action is pretransitive (for every $u,v\in X$ there is some $g\in G$ with $g\cdot u=v$) if and only if the orbit $\{g\cdot a:g\in G\}$ of $a$ is all of $X$.

## Idea

If $u$ and $v$ can both be reached from $a$, first undo a move taking $a$ to $u$ and then use a move from $a$ to $v$. This explains why testing just one starting point suffices for groups.

Source: Mathlib, [`MulAction.isPretransitive_iff_orbit_eq_univ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Transitive.lean#L53 "MulAction.isPretransitive_iff_orbit_eq_univ").

## Statements

- [Transitivity detected by the orbit of a chosen point](basepoint-test.md)
