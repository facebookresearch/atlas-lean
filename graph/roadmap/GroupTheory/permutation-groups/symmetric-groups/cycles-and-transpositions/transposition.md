# Transposition

Let $X$ be a set, finite or not. A permutation $f$ of $X$ is a *transposition* if there are elements $x \ne y$ of $X$ such that $f$ is the swap $(x\ y)$: the permutation of $X$ that sends $x$ to $y$, sends $y$ to $x$ and fixes every other element of $X$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, p. 66, where, for $X = \{1, \dots, n\}$, a transposition is a cycle of length $2$.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Equiv.Perm.IsSwap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Support.lean#L192 "Equiv.Perm.IsSwap"), in `Mathlib.GroupTheory.Perm.Support`.
