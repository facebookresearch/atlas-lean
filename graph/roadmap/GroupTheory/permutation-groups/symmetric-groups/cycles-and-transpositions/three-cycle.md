# 3-cycle

Let $X$ be a finite set and let $\sigma$ be a permutation of $X$. The *cycle type* of $\sigma$ is the multiset of the numbers of points moved by the cycles in the [decomposition of $\sigma$ into disjoint cycles](disjoint-cycle-decomposition.md); fixed points contribute nothing to it. Then $\sigma$ is a *3-cycle* if its cycle type is $\{3\}$: the decomposition consists of a single [cycle](cycle.md), and that cycle moves exactly three points. That is, $\sigma = (a\ b\ c)$ for three distinct elements $a, b, c$ of $X$: $\sigma$ sends $a \mapsto b \mapsto c \mapsto a$ and fixes every other element.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, pp. 66–67, where the cycles of length three of $\{1, \dots, n\}$ appear in Corollary 4.28.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Equiv.Perm.IsThreeCycle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Cycle/Type.lean#L617 "Equiv.Perm.IsThreeCycle"), in `Mathlib.GroupTheory.Perm.Cycle.Type`. Its cycle type, which leaves out fixed points, is [`Equiv.Perm.cycleType`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Cycle/Type.lean#L50 "Equiv.Perm.cycleType").
