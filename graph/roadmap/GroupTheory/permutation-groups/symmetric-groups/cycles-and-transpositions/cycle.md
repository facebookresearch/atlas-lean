# Cycle: a nonidentity permutation whose moved points form one orbit

Let $X$ be a set, finite or not, and let $f$ be a permutation of $X$. Then $f$ is a *cycle* if there is an element $x \in X$ with $f(x) \ne x$ such that every $y \in X$ with $f(y) \ne y$ is equal to $f^i(x)$ for some integer $i$ (positive, negative or zero). A cycle moves at least one point, so the identity permutation is not a cycle.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, p. 66, which, for $X = \{1, \dots, n\}$, writes $(i_1\ i_2 \dots i_r)$, with $i_1, \dots, i_r$ distinct, for the permutation sending $i_1 \mapsto i_2 \mapsto \dots \mapsto i_r \mapsto i_1$ and fixing every other point, calls it a cycle of length $r$, and counts the identity as the cycle $(i)$ of length $1$; the definition above leaves the identity out.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Equiv.Perm.IsCycle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Cycle/Basic.lean#L229 "Equiv.Perm.IsCycle"), in `Mathlib.GroupTheory.Perm.Cycle.Basic`.
